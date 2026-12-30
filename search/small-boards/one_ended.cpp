// Second, separately written full search for magic knight's tours on m x n (at most 64 squares).
// It walks 1, 2, 3, ... from one end only. After each step every row and column must still be able to reach its sum with the numbers that are left,
// where a line has equally many squares of both colours and the odd and even numbers go to different colours.
// Usage: ./one_ended ROWS COLUMNS [PART PARTS]
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <ctime>
#include <vector>
#include <algorithm>
using namespace std;
typedef uint64_t B;
static int m, n, N, need[24], line_of[64][2];          // need[l]: what line l still has to add up to
static B nbr[64], mask[24], colour[2];
static long long nodes, found;
static int lowsum[2][66][9], highsum[2][66][9];        // sum of the r smallest / largest numbers > k of a given parity (parity of the numbers)

static void walk(int at, int k, B free) {              // number k stands on `at`
    ++nodes;
    if (k == N) { ++found; return; }
    int c0 = (colour[0] >> at & 1) ? 0 : 1;            // colour of the square with number k; numbers of the parity of k+1 go to the other colour
    int p0 = k & 1;
    for (int l = 0; l < m + n; ++l) {
        int same = __builtin_popcountll(free & mask[l] & colour[c0]), other = __builtin_popcountll(free & mask[l] & colour[1 - c0]);
        if (lowsum[p0][k][same] + lowsum[1 - p0][k][other] > need[l] || highsum[p0][k][same] + highsum[1 - p0][k][other] < need[l]) return;
    }
    B open = free | (B(1) << at);
    int ends = 0;
    for (B f = free; f; f &= f - 1) {
        int d = __builtin_popcountll(nbr[__builtin_ctzll(f)] & open);
        if (d == 0 || (d == 1 && ++ends > 1)) return;
    }
    for (B x = nbr[at] & free; x; x &= x - 1) {
        int to = __builtin_ctzll(x);
        need[line_of[to][0]] -= k + 1; need[line_of[to][1]] -= k + 1;
        walk(to, k + 1, free & ~(B(1) << to));
        need[line_of[to][0]] += k + 1; need[line_of[to][1]] += k + 1;
    }
}

static bool readInt(const char*s,long long lo,long long hi,long long&x){char*e;errno=0;x=strtoll(s,&e,10);return *s&&!*e&&!errno&&x>=lo&&x<=hi;}

int main(int argc, char **argv) {
    long long x[4] = {0, 0, 0, 1};
    bool good = (argc == 3 || argc == 5) && readInt(argv[1], 2, 16, x[0]) && readInt(argv[2], 2, 16, x[1]) && x[0] % 2 == 0 && x[1] % 2 == 0 && x[0] * x[1] <= 64;
    if (good && argc == 5) good = readInt(argv[4], 1, 1000000, x[3]) && readInt(argv[3], 0, x[3] - 1, x[2]);
    if (!good) { fprintf(stderr, "usage: one_ended ROWS COLUMNS [PART PARTS]\nneeds even sides up to 16, at most 64 cells, and 0 <= PART < PARTS\n"); return 2; }
    m = x[0]; n = x[1]; N = m * n;
    int part = x[2], parts = x[3];
    for (int s = 0; s < N; ++s) {
        int r = s / n, c = s % n;
        line_of[s][0] = r; line_of[s][1] = m + c;
        mask[r] |= B(1) << s; mask[m + c] |= B(1) << s; colour[(r + c) & 1] |= B(1) << s;
        for (int t = 0; t < N; ++t) { int a = abs(r - t / n), b = abs(c - t % n); if (a * b == 2) nbr[s] |= B(1) << t; }
    }
    for (int p = 0; p < 2; ++p) for (int k = 0; k <= N; ++k) for (int r = 0; r < 9; ++r) {
        vector<int> v; for (int x = k + 1; x <= N; ++x) if ((x & 1) == p) v.push_back(x);
        int a = 0, b = 0;
        if ((int)v.size() < r) { a = 1 << 20; b = -1; }
        else for (int i = 0; i < r; ++i) { a += v[i]; b += v[v.size() - 1 - i]; }
        lowsum[p][k][r] = a; highsum[p][k][r] = b;
    }
    // start squares up to the four symmetries of the board, split further by the first two moves
    int job = 0;
    for (int s = 0; s < N; ++s) {
        int r = s / n, c = s % n;
        if (r > m - 1 - r || c > n - 1 - c) continue;
        for (int l = 0; l < m; ++l) need[l] = n * (N + 1) / 2;
        for (int l = 0; l < n; ++l) need[m + l] = m * (N + 1) / 2;
        need[r] -= 1; need[m + c] -= 1;
        B all = N == 64 ? ~B(0) : (B(1) << N) - 1, f0 = all & ~(B(1) << s);
        for (int a = 0; a < N; ++a) if (nbr[s] >> a & 1) for (int b = 0; b < N; ++b) if ((nbr[a] & f0) >> b & 1 && b != a) {
            if (job++ % parts != part) continue;
            for (int q = 0; q < 2; ++q) { need[line_of[a][q]] -= 2; need[line_of[b][q]] -= 3; }
            walk(b, 3, f0 & ~(B(1) << a) & ~(B(1) << b));
            for (int q = 0; q < 2; ++q) { need[line_of[a][q]] += 2; need[line_of[b][q]] += 3; }
        }
    }
    printf("%dx%d part %d/%d jobs %d nodes %lld tours found %lld t=%.1f\n", m, n, part, parts, job, nodes, found, (double)clock() / CLOCKS_PER_SEC);
}
