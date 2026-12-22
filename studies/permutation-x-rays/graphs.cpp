// An independent count using degree-two multigraphs and direct sums.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using U = std::uint64_t;
constexpr int N = 21;
constexpr U one(int i) { return U{1} << i; }
int low(U mask) { return std::countr_zero(mask); }
int high(U mask) { return std::bit_width(mask) - 1; }

using Distribution = std::array<U, N+1>;

class GraphSearch {
    int need[2 * N]{};

    // Singles and doubles are the disjoint sets of vertices of residual
    // degrees one and two. A loop uses both incidences at its vertex.
    bool fill(U singles, U doubles, U labels) {
        U live = singles | doubles;
        if (!live) return true;
        int v = 0, least = 2*N;
        U choices = 0;
        for (U t = live; t; t &= t-1) {
            int u = low(t);
            U adjacent = (labels >> u) & live;
            if (one(u) & singles) adjacent &= ~one(u);
            if (!adjacent) return false;
            int width = std::popcount(adjacent);
            if (width < least) {
                v = u;
                choices = adjacent;
                least = width;
            }
        }
        // Remove all remaining edges at v, in unordered pairs if necessary.
        U a = singles & ~one(v), b = doubles & ~one(v);
        bool single = (singles & one(v)) != 0;
        if (!single && (choices & one(v))) {
            int s = v + v;
            --need[s];
            bool ok = fill(a,b,need[s] ? labels : labels ^ one(s));
            ++need[s];
            if (ok) return true;
            choices ^= one(v);
        }
        for (U t = choices; t; t &= t-1) {
            int i = low(t), s = i + v;
            --need[s];
            U next = need[s] ? labels : labels ^ one(s);
            bool ok = false;
            if (single) {
                ok = fill(a ^ one(i), b & ~one(i), next);
            } else {
                if (need[s] && (b & one(i))) {
                    --need[s];
                    ok = fill(a, b ^ one(i), need[s] ? labels : next ^ one(s));
                    ++need[s];
                }
                for (U pairs = t & (t-1); !ok && pairs; pairs &= pairs-1) {
                    int j = low(pairs), s2 = j + v;
                    --need[s2];
                    ok = fill(a ^ one(i) ^ one(j), b & ~(one(i) | one(j)),
                              need[s2] ? next : next ^ one(s2));
                    ++need[s2];
                }
            }
            ++need[s];
            if (ok) return true;
        }
        return false;
    }

    bool alternative(U active, U labels, int i, int j) {
        // At least one edge at the new vertex i must be different.
        U choices = (labels >> i) & active & ~one(j);
        for (; choices; choices &= choices-1) {
            int v = low(choices), s = v+i;
            --need[s];
            bool ok = fill(one(i) ^ one(v), active & ~(one(i) | one(v)),
                           need[s] ? labels : labels ^ one(s));
            ++need[s];
            if (ok) return true;
        }
        return false;
    }

public:
    Distribution irreducible{};

    void enumerate(U rest, U active, U labels) {
        if (!rest) {
            int run = 0, length = 0;
            while (labels) {
                length = (labels & 1) ? length+1 : 0;
                run = std::max(run, length);
                labels >>= 1;
            }
            ++irreducible[run];
            return;
        }
        // A proper closed suffix gives a direct sum.
        if (active && (rest & (rest+1)) == 0) return;
        int i = high(rest);
        for (U t = rest; t; t &= t-1) {
            int j = low(t), count = (i == j ? 1 : 2);
            U enlarged = active | one(i) | one(j);
            U sums = labels | one(i+j);
            need[i+j] += count;
            if (!alternative(enlarged, sums, i, j))
                enumerate(rest & ~enlarged, enlarged, sums);
            need[i+j] -= count;
        }
    }
};

int main(int argc, char **argv) {
    int last = argc>1 ? std::atoi(argv[1]) : 12;
    if (last<1 || last>N) return 1;
    Distribution all[N+1]{}, first[N+1]{};
    all[0][0]=1;
    std::cout << "n\ttotal\tcounts_by_longest_run_starting_at_one\n";
    for (int n=1; n<=last; ++n) {
        GraphSearch g;
        g.enumerate(one(n)-1,0,0);
        first[n] = g.irreducible;
        for (int a=1; a<=n; ++a)
            for (int i=1; i<=a; ++i)
                for (int j=0; j<=n-a; ++j)
                    all[n][std::max(i,j)] += first[a][i] * all[n-a][j];
        U total=0;
        int length = 0;
        for (int i=1; i<=n; ++i) {
            total += all[n][i];
            if (all[n][i]) length=i;
        }
        std::cout << n << '\t' << total << '\t';
        for (int i=1; i<=length; ++i) std::cout << (i==1 ? "" : ",") << all[n][i];
        std::cout << std::endl;
    }
}
