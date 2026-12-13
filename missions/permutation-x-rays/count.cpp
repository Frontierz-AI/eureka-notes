// Counts permutations determined by their antidiagonal sums, by longest positive run.
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using Mask = std::uint64_t;
constexpr int limit = 21;
constexpr Mask bit(int i) { return Mask{1} << i; }
int first(Mask x) { return std::countr_zero(x); }

using Histogram = std::uint64_t[limit + 1];
Histogram totals[limit + 1]{};

struct Search {
    int multiplicity[2 * limit]{};
    Histogram counts{};

    // Each column j is also stored at bit 63-j. For sum s, a shift then
    // gives all rows i for which the complementary column s-i is free.
    bool complete(Mask rows, Mask cols, Mask reversed, Mask sums) {
        if (!rows) return true;
        int row = -1, fewest = limit + 1;
        Mask choices = 0;
        for (Mask r = rows; r; r &= r - 1) {
            int i = first(r);
            Mask c = cols & (sums >> i);
            int size = std::popcount(c);
            if (!size) return false;
            if (size < fewest) {
                fewest = size;
                row = i;
                choices = c;
            }
        }
        if (fewest > 1) {
            for (Mask t = sums; t; t &= t - 1) {
                int s = first(t);
                Mask candidates = rows & (reversed >> (63 - s));
                int capacity = std::popcount(candidates);
                if (capacity < multiplicity[s]) return false;
                if (capacity == multiplicity[s]) {
                    row = first(candidates);
                    choices = bit(s - row);
                    break;
                }
            }
        }
        return try_row(rows, cols, reversed, sums, row, choices);
    }

    bool try_row(Mask rows, Mask cols, Mask reversed, Mask sums, int i, Mask choices) {
        for (Mask c = choices; c; c &= c - 1) {
            int j = first(c), s = i + j;
            bool last = --multiplicity[s] == 0;
            bool found = complete(rows ^ bit(i), cols ^ bit(j), reversed ^ bit(63 - j),
                                  last ? sums ^ bit(s) : sums);
            ++multiplicity[s];
            if (found) return true;
        }
        return false;
    }

    // Only involutions can be unique. At entry the occupied submatrix
    // already has a unique completion for its own list of sums.
    void visit(Mask left, Mask used, Mask reversed, Mask sums) {
        // A closed prefix forces its own square, with one empty label
        // before any suffix. Suffix runs therefore combine by maximum.
        if (used && (used & (used + 1)) == 0) {
            int run = 0;
            for (Mask s = sums; s; s &= s >> 1) ++run;
            int n = std::popcount(left);
            for (int j = 0; j <= n; ++j)
                counts[run < j ? j : run] += totals[n][j];
            return;
        }
        int i = first(left);
        for (Mask t = left; t; t &= t - 1) {
            int j = first(t);
            Mask pair = bit(i) | bit(j);
            Mask active = used | pair;
            Mask reverse = reversed | bit(63 - i) | bit(63 - j);
            Mask labels = sums | bit(i + j);
            int weight = i == j ? 1 : 2;
            multiplicity[i + j] += weight;

            // Any new alternative changes entry (i,j) or (j,i).
            // Transposition lets us require a change in either chosen row.
            Mask a = active & (labels >> i) & ~bit(j);
            Mask b = active & (labels >> j) & ~bit(i);
            bool change = std::popcount(a) <= std::popcount(b)
                ? try_row(active, active, reverse, labels, i, a)
                : try_row(active, active, reverse, labels, j, b);
            if (!change) visit(left ^ pair, active, reverse, labels);
            multiplicity[i + j] -= weight;
        }
    }
};

int main(int argc, char **argv) {
    int last = argc > 1 ? std::atoi(argv[1]) : 12;
    if (last < 1 || last > limit) return 1;
    std::cout << "n\ttotal\tcounts_by_longest_run_starting_at_one\n";
    totals[0][0] = 1;
    for (int n = 1; n <= last; ++n) {
        Search search;
        search.visit(bit(n) - 1, 0, 0, 0);
        std::uint64_t total = 0;
        int length = 0;
        for (int k = 1; k <= n; ++k) {
            totals[n][k] = search.counts[k];
            total += search.counts[k];
            if (search.counts[k]) length = k;
        }
        std::cout << n << '\t' << total << '\t';
        for (int k = 1; k <= length; ++k)
            std::cout << (k == 1 ? "" : ",") << search.counts[k];
        std::cout << std::endl;
    }
}
