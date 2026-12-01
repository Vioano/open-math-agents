// The original entry point relies on the implicit return from main. This
// harness gives it a new name and never invokes it.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main source_main
#include "../verify.cpp"
#undef main
#pragma GCC diagnostic pop
int main(int argc,char**argv){
 ProductVerifier c(716);
 for(int k=1;k<argc;k++){int x=atoi(argv[k]);c.missing[x/8]^=(1<<(x%8));}
 c.run(2,358);
}
