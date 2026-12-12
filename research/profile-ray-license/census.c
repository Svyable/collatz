/* Exact census of parity-uniform Profile rays k = r mod 2^m, clock
   a <= m+4, m = 11..24. Asserts ray/primitive counts, equal clock
   odd-count law oL = oR + 2 for every ray, and first-appearance
   moduli of the needed k%32 residues {1,2,4,5,10,14,17,18,21,29}.
   No Collatz/Residual11/StepOn/discharge claim. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
int main(void) {
  static const long expect_rays[14] = {1,3,9,30,93,259,682,1730,4250,10179,23888,55130,125480,282034};
  static const long expect_prim[14] = {1,1,3,12,33,73,164,366,790,1679,3530,7354,15220,31074};
  /* cumulative needed-residue bitmask (bit res) present at each m */
  static const uint32_t expect_need[14] = {
    0,0,0,0, /* m=11..14: none */
    (1u<<4), /* 15 */
    (1u<<4)|(1u<<1), /* 16 */
    (1u<<4)|(1u<<1)|(1u<<14)|(1u<<17)|(1u<<29), /* 17 */
    (1u<<4)|(1u<<1)|(1u<<14)|(1u<<17)|(1u<<29)|(1u<<5), /* 18 */
    (1u<<4)|(1u<<1)|(1u<<14)|(1u<<17)|(1u<<29)|(1u<<5)|(1u<<2), /* 19 */
    (1u<<4)|(1u<<1)|(1u<<14)|(1u<<17)|(1u<<29)|(1u<<5)|(1u<<2)|(1u<<10), /* 20 */
    (1u<<4)|(1u<<1)|(1u<<14)|(1u<<17)|(1u<<29)|(1u<<5)|(1u<<2)|(1u<<10), /* 21 */
    (1u<<4)|(1u<<1)|(1u<<14)|(1u<<17)|(1u<<29)|(1u<<5)|(1u<<2)|(1u<<10)|(1u<<21), /* 22 */
    (1u<<1)|(1u<<2)|(1u<<4)|(1u<<5)|(1u<<10)|(1u<<14)|(1u<<17)|(1u<<18)|(1u<<21)|(1u<<29), /* 23 */
    (1u<<1)|(1u<<2)|(1u<<4)|(1u<<5)|(1u<<10)|(1u<<14)|(1u<<17)|(1u<<18)|(1u<<21)|(1u<<29) /* 24 */
  };
  for (int m = 11; m <= 24; m++) {
    uint64_t M = 1ULL << m;
    long rays = 0, prim = 0;
    uint32_t need = 0;
    for (uint64_t r = 0; r < M; r++) {
      __int128 La = 10 + 144 * (__int128)r, Lc = 144 * (__int128)M;
      __int128 Ra = 89 + 1296 * (__int128)r, Rc = 1296 * (__int128)M;
      int oL = 0, oR = 0;
      for (int a = 1; a <= m + 4; a++) {
        if (La % 2 == 0) { La /= 2; Lc /= 2; } else { La = (3*La+1)/2; Lc = 3*Lc/2; oL++; }
        if (Ra % 2 == 0) { Ra /= 2; Rc /= 2; } else { Ra = (3*Ra+1)/2; Rc = 3*Rc/2; oR++; }
        if (La == Ra && Lc == Rc) {
          if (oL != oR + 2) { fprintf(stderr, "odd-count law fails m=%d r=%llu\n", m, (unsigned long long)r); return 1; }
          rays++; if (a == m + 4) prim++;
          need |= 1u << (r % 32);
          break;
        }
      }
    }
    uint32_t needmask = need & ((1u<<1)|(1u<<2)|(1u<<4)|(1u<<5)|(1u<<10)|(1u<<14)|(1u<<17)|(1u<<18)|(1u<<21)|(1u<<29));
    printf("m=%d rays=%ld prim=%ld density=%.6f\n", m, rays, prim, (double)rays / (double)M);
    if (rays != expect_rays[m-11] || prim != expect_prim[m-11] || needmask != expect_need[m-11]) {
      fprintf(stderr, "census mismatch m=%d\n", m); return 1;
    }
  }
  printf("CENSUS OK (equal clock oL=oR+2 for every ray; all needed residues by m=23, res 18 last)\n");
  return 0;
}
