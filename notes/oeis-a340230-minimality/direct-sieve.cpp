// Independent exhaustive check for OEIS A340230(7).
// Factor every integer in [first, last + 6] with a segmented prime sieve.
// Usage: direct-sieve first last. Both endpoints for the starting value are included.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using U64 = std::uint64_t;
constexpr U64 maximum_start = 213536830501;
constexpr U64 block_length = 65536;

std::vector<unsigned> sieve_primes(U64 limit) {
    unsigned bound = 1;
    while (U64(bound+1) * (bound+1) <= limit) ++bound;
    std::vector<bool> prime(bound + 1, true);
    std::vector<unsigned> primes;
    for (unsigned p = 2; p <= bound; ++p) {
        if (!prime[p]) continue;
        primes.push_back(p);
        if (U64(p) * p <= bound)
            for (unsigned j = p*p; j <= bound; j += p) prime[j] = false;
    }
    return primes;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const U64 first = std::stoull(argv[1]), last = std::stoull(argv[2]);
    if (!first || first > last || last > maximum_start) return 2;
    const auto started = std::chrono::steady_clock::now();
    const auto primes = sieve_primes(last + 6);
    std::vector<U64> remaining(block_length);
    std::vector<unsigned> count(block_length);
    unsigned doubled = 0, previous = 0;
    U64 hits = 0, checked = 0;
    for (U64 lo = first; lo <= last + 6; lo += block_length) {
        const U64 hi = std::min(last + 6, lo + block_length - 1);
        for (U64 j = 0; j <= hi-lo; ++j) {
            remaining[j] = lo+j;
            count[j] = 1;
        }
        for (unsigned p : primes) {
            if (U64(p)*p > hi) break;
            for (U64 n = lo + ((p - lo % p) % p); n <= hi; n += p) {
                U64 &rest = remaining[n-lo];
                unsigned exponent = 0;
                do {
                    rest /= p;
                    ++exponent;
                } while (rest % p == 0);
                count[n-lo] *= exponent+1;
            }
        }
        for (U64 j = 0; j <= hi-lo; ++j) {
            const unsigned value = count[j] * (remaining[j] > 1 ? 2 : 1);
            doubled = (previous && value == 2*previous) ? doubled+1 : 0;
            previous = value;
            if (doubled >= 6) {
                ++hits;
                std::cout << "hit " << lo+j-6 << " tau_at_end " << value << std::endl;
            }
        }
        checked += hi-lo+1;
        if (checked % (block_length*32768) == 0)
            std::cout << "through " << hi << std::endl;
    }
    std::cout << "first " << first << " last " << last << " values " << checked
              << " hits " << hits << " seconds "
              << std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count()
              << std::endl;
}
