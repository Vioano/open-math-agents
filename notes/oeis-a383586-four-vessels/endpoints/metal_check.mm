#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using Clock = std::chrono::steady_clock;
struct Row {
  uint16_t a, b;
  uint32_t word;
};
int main(int argc, char **argv) {
  @autoreleasepool {
    if (argc != 4) {
      fprintf(stderr,
              "usage: endpoints-gpu program.metal sum expected_diameter\n");
      return 2;
    }
    uint32_t total = atoi(argv[2]), target = atoi(argv[3]);
    id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
    NSError *err = nil;
    NSString *shader = [NSString
        stringWithContentsOfFile:[NSString stringWithUTF8String:argv[1]]
                        encoding:NSUTF8StringEncoding
                           error:&err];
    id<MTLLibrary> lib = [dev newLibraryWithSource:shader
                                           options:nil
                                             error:&err];
    if (!lib) {
      fprintf(stderr, "%s\n", err.description.UTF8String);
      return 3;
    }
    auto prog = [dev
        newComputePipelineStateWithFunction:[lib newFunctionWithName:@"iterate"]
                                      error:&err];
    if (!prog || prog.threadExecutionWidth != 32) {
      fprintf(stderr, "pipeline error %s\n", err.description.UTF8String);
      return 4;
    }
    auto queue = [dev newCommandQueue];
    std::vector<Row> rows;
    std::vector<uint32_t> first;
    uint64_t words = 0, states = 0;
    for (unsigned a = 0; 4 * a <= total; a++) {
      first.push_back(rows.size());
      for (unsigned b = a; a + 3 * b <= total; b++) {
        rows.push_back({uint16_t(a), uint16_t(b), uint32_t(words)});
        unsigned length = (total - a - b) / 2 - b + 1;
        words += (length + 31) / 32;
        states += length;
      }
    }
    if (words > UINT32_MAX || total > 32767 || states == 0)
      return 5;
    auto f = [dev newBufferWithBytes:first.data()
                              length:first.size() * 4
                             options:MTLResourceStorageModeShared];
    auto r = [dev newBufferWithBytes:rows.data()
                              length:rows.size() * sizeof(Row)
                             options:MTLResourceStorageModeShared];
    unsigned nrows = rows.size();
    rows.clear();
    rows.shrink_to_fit();
    auto prev = [dev newBufferWithLength:words * 4
                                 options:MTLResourceStorageModeShared];
    auto next = [dev newBufferWithLength:words * 4
                                 options:MTLResourceStorageModeShared];
    if (!prev || !next) {
      fprintf(stderr, "buffer allocation failed\n");
      return 6;
    }
    printf("S=%u target=%u states=%llu bitmap_bytes=%llu rows=%u\n", total,
           target, states, words * 4, nrows);
    fflush(stdout);
    uint64_t count = 0;
    auto start = Clock::now();
    for (unsigned d = 0; d <= target; d++) {
      @autoreleasepool {
        unsigned mode = d == 0 ? 0 : count * 50 < states ? 1 : 2;
        if (mode == 1) {
          auto cm = [queue commandBuffer];
          auto bl = [cm blitCommandEncoder];
          [bl copyFromBuffer:prev
                   sourceOffset:0
                       toBuffer:next
              destinationOffset:0
                           size:words * 4];
          [bl endEncoding];
          [cm commit];
          [cm waitUntilCompleted];
          if (cm.status == MTLCommandBufferStatusError)
            return 7;
        }
        for (unsigned startRow = 0; startRow < nrows; startRow += 8192) {
          @autoreleasepool {
            auto cm = [queue commandBuffer];
            auto e = [cm computeCommandEncoder];
            [e setComputePipelineState:prog];
            [e setBuffer:r offset:0 atIndex:0];
            [e setBuffer:f offset:0 atIndex:1];
            [e setBuffer:prev offset:0 atIndex:2];
            [e setBuffer:next offset:0 atIndex:3];
            uint32_t v[] = {total, mode, startRow, 0};
            [e setBytes:v length:16 atIndex:4];
            [e dispatchThreadgroups:MTLSizeMake(std::min<unsigned>(
                                                    8192, nrows - startRow),
                                                1, 1)
                threadsPerThreadgroup:MTLSizeMake(128, 1, 1)];
            [e endEncoding];
            [cm commit];
            [cm waitUntilCompleted];
            if (cm.status == MTLCommandBufferStatusError) {
              fprintf(stderr, "%s\n", cm.error.description.UTF8String);
              return 8;
            }
          }
        }
        count = 0;
        const uint32_t *bits = (const uint32_t *)next.contents;
        for (uint64_t x = 0; x < words; x++)
          count += __builtin_popcount(bits[x]);
        printf("%u %s %llu/%llu time=%.3f\n", d,
               mode == 1   ? "push"
               : mode == 2 ? "pull"
                           : "init",
               count, states,
               std::chrono::duration<double>(Clock::now() - start).count());
        fflush(stdout);
        std::swap(prev, next);
        if ((count == states) != (d == target))
          return 1;
      }
    }
    return 0;
  }
}
