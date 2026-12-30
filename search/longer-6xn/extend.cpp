// Make closed magic knight's tours longer by 4 columns.
//
//   ./extend ROWS COLUMNS OUTFILE [max_cuts=2] [max_new=2000] [width=4] < tours
//
// Input: closed magic tours ROWS x COLUMNS, as tables of numbers.
// Each tour is tried in all its forms (mirror images, other magic starting cells).
// Up to max_cuts moves near the right side are opened, and one path through the
// new strip is put into each opening, so that the paths fill the strip. Every
// line must keep its sum. New tours go to OUTFILE at once (append, no repeats).
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> Tour;                 // tour[i] = cell at time i+1; cell = r*64+c
static int M, NC, W, maxCuts; static size_t maxNew;
static set<Tour> seen; static size_t found = 0; static string outName;
static bool adj(int a, int b) { int r = abs(a/64-b/64), c = abs(a%64-b%64); return r*c == 2; }

static bool magic(const Tour& t, int cols) {
    int N = t.size(); vector<int> R(M), C(cols);
    for (int i = 0; i < N; i++) { R[t[i]/64] += i+1; C[t[i]%64] += i+1; if (!adj(t[i], t[(i+1)%N])) return false; }
    for (int x : R) if (x*2 != cols*(N+1)) return false;
    for (int x : C) if (x*2 != M*(N+1)) return false;
    return true;
}
static Tour flip(const Tour& t, int cols, int k) {
    Tour u = t;
    for (int& x : u) { int r = x/64, c = x%64; if (k&1) r = M-1-r; if (k&2) c = cols-1-c; x = r*64+c; }
    if (k&4) reverse(u.begin(), u.end());
    return u;
}
static Tour canon(const Tour& t, int cols) { Tour b = t; for (int k = 1; k < 8; k++) b = min(b, flip(t, cols, k)); return b; }
static void emit(const Tour& t) {
    int cols = NC + W;
    if (!magic(t, cols)) { fprintf(stderr, "internal error: not magic\n"); exit(3); }
    if (!seen.insert(canon(t, cols)).second) return;
    vector<int> b(M*cols); for (size_t i = 0; i < t.size(); i++) b[t[i]/64*cols + t[i]%64] = i+1;
    FILE* f = fopen(outName.c_str(), "a"); if (!f) { perror("output"); exit(3); }
    for (int r = 0; r < M; r++) for (int c = 0; c < cols; c++) fprintf(f, "%3d%c", b[r*cols+c], c+1 < cols ? ' ' : '\n');
    fprintf(f, "\n"); fclose(f); found++;
}

// One problem: old tour, openings, lengths, and how many strip cells come first.
struct Fill {
    const Tour& old; vector<int> cut, len; int front, N, S;
    vector<int> rowLeft, colLeft, rowCnt, colCnt, seq, val; vector<char> used; long long nodes = 0;
    vector<int> from, to; vector<vector<int>> path;
    Fill(const Tour& t, vector<int> c, vector<int> l, int f) : old(t), cut(c), len(l), front(f), N(t.size()), S(M*W), used(64*64) {}
    // cut[i] = t: opened between times t and t+1 (t = N: the closing move)
    void run(const vector<int>& rowNeed) {
        rowLeft = rowNeed; colLeft.assign(W, M*(N+S+1)/2); rowCnt.assign(M, W); colCnt.assign(W, M);
        path.assign(cut.size(), {}); go(0, 0);
    }
    int valueOf(int i, int j) {            // number of the j-th cell of path i in the new tour
        int before = front; for (int k = 0; k < i; k++) before += len[k];
        if (cut[i] == N) { int v = N + before + j + 1; return v > N+S ? v - (N+S) : v; }
        return cut[i] + before + j + 1;
    }
    void go(int i, int j) {
        if (found >= maxNew || ++nodes > 20000000) return;
        if (i == (int)cut.size()) { finish(); return; }
        int last = j ? path[i].back() : old[cut[i]-1];
        if (j == len[i]) { if (adj(last, old[cut[i] % N])) go(i+1, 0); return; }
        int v = valueOf(i, j);
        static const int dr[8] = {1,1,-1,-1,2,2,-2,-2}, dc[8] = {2,-2,2,-2,1,-1,1,-1};
        for (int d = 0; d < 8; d++) {
            int r = last/64 + dr[d], c = last%64 + dc[d];
            if (r < 0 || r >= M || c < NC || c >= NC+W) continue;
            int x = r*64+c, s = c-NC; if (used[x]) continue;
            if (rowLeft[r] < v || colLeft[s] < v) continue;
            if (rowCnt[r] == 1 && rowLeft[r] != v) continue;
            if (colCnt[s] == 1 && colLeft[s] != v) continue;
            used[x] = 1; rowLeft[r] -= v; colLeft[s] -= v; rowCnt[r]--; colCnt[s]--; path[i].push_back(x);
            go(i, j+1);
            path[i].pop_back(); rowCnt[r]++; colCnt[s]++; rowLeft[r] += v; colLeft[s] += v; used[x] = 0;
        }
    }
    void finish() {
        Tour t(N+S, -1); size_t k = 0; int shift = front;
        for (int x = 1; x <= N; x++) {
            t[x+shift-1] = old[x-1];
            if (k < cut.size() && cut[k] == x) {
                for (int j = 0; j < len[k]; j++) t[valueOf(k, j)-1] = path[k][j];
                shift += len[k]; k++;
            }
        }
        emit(t);
    }
};

static void tryTour(const Tour& t) {
    int N = t.size(), S = M*W; vector<int> cand;
    for (int i = 1; i <= N; i++) if (t[i-1]%64 >= NC-2 && t[i%N]%64 >= NC-2) cand.push_back(i);
    vector<int> cut, len;
    function<void(int)> lengths = [&](int left) {
        size_t i = len.size();
        if (i + 1 == cut.size()) {
            len.push_back(left);
            int fmax = cut.back() == N ? left : 0;
            for (int front = 0; front <= fmax; front++) {
                vector<int> R(M), C(NC); size_t k = 0; int shift = front;
                for (int x = 1; x <= N; x++) { R[t[x-1]/64] += shift; C[t[x-1]%64] += shift; if (k < cut.size() && cut[k] == x) shift += len[k++]; }
                bool ok = true; for (int x : C) ok &= x*2 == M*S;
                if (!ok) continue;
                vector<int> need(M);
                for (int r = 0; r < M; r++) { need[r] = ((NC+W)*(N+S+1) - NC*(N+1))/2 - R[r]; ok &= need[r] > 0; }
                if (ok) Fill(t, cut, len, front).run(need);
            }
            len.pop_back(); return;
        }
        for (int l = 2; l + 2*(int)(cut.size()-i-1) <= left; l += 2) { len.push_back(l); lengths(left-l); len.pop_back(); }
    };
    function<void(size_t)> choose = [&](size_t s) {
        if (!cut.empty()) lengths(S);
        if ((int)cut.size() == maxCuts) return;
        for (size_t i = s; i < cand.size() && found < maxNew; i++) { cut.push_back(cand[i]); choose(i+1); cut.pop_back(); }
    };
    choose(0);
}

static vector<Tour> readTours(istream& in, int cols) {
    vector<Tour> v; vector<int> a; int x; while (in >> x) a.push_back(x);
    int N = M*cols; if (a.size() % N) { fprintf(stderr, "input is not made of %dx%d tables\n", M, cols); exit(2); }
    for (size_t s = 0; s < a.size(); s += N) {
        Tour t(N, -1); bool ok = true;
        for (int i = 0; i < N; i++) { int k = a[s+i]; if (k < 1 || k > N || t[k-1] >= 0) { ok = false; break; } t[k-1] = i/cols*64 + i%cols; }
        if (ok && magic(t, cols)) v.push_back(t); else fprintf(stderr, "skipped table %zu: not a closed magic tour\n", s/N+1);
    }
    return v;
}
static bool readInt(const char*s,long long lo,long long hi,long long&x){char*e;errno=0;x=strtoll(s,&e,10);return *s&&!*e&&!errno&&x>=lo&&x<=hi;}
int main(int argc, char** argv) {
    if (argc < 4 || argc > 7) { fprintf(stderr, "usage: extend ROWS COLUMNS OUTFILE [max_cuts] [max_new] [width] < tours\n"); return 2; }
    // cells are r*64+c and the tables have 64*64 entries: at most 64 rows and 60 columns
    long long a[5] = {0, 0, 2, 2000, 4};
    bool good = readInt(argv[1], 3, 64, a[0]) && readInt(argv[2], 3, 59, a[1]) && (argc < 5 || readInt(argv[4], 1, 100, a[2]))
        && (argc < 6 || readInt(argv[5], 1, 1000000000, a[3])) && (argc < 7 || readInt(argv[6], 1, 57, a[4]));
    if (!good || a[1] + a[4] > 60 || a[0] * a[4] % 2) { fprintf(stderr, "bad size or limit: 3 to 64 rows, at most 60 columns in the end, an even number of new cells\n"); return 2; }
    M = a[0]; NC = a[1]; outName = argv[3]; maxCuts = a[2]; maxNew = a[3]; W = a[4];
    { ifstream f(outName); if (f) for (auto& t : readTours(f, NC+W)) seen.insert(canon(t, NC+W)); }
    auto tours = readTours(cin, NC); size_t i = 0;
    for (auto& t : tours) {
        size_t before = found; set<Tour> forms; int N = t.size();
        for (int s = 0; s < N; s++) { Tour u(t.begin()+s, t.end()); u.insert(u.end(), t.begin(), t.begin()+s);
            if (magic(u, NC)) for (int k = 0; k < 4; k++) forms.insert(flip(u, NC, k)); }
        for (auto& u : forms) if (found < maxNew) tryTour(u);
        printf("tour %zu of %zu: %zu forms, %zu new\n", ++i, tours.size(), forms.size(), found-before); fflush(stdout);
        if (found >= maxNew) break;
    }
    printf("%zu new tours %dx%d in %s\n", found, M, NC+W, outName.c_str());
}
