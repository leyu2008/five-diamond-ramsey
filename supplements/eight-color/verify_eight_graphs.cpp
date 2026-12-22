#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
using Graph = std::uint32_t;
using Subsets = std::uint64_t;
constexpr int vertex_count = 8;
constexpr unsigned vertex_set = (1u << vertex_count) - 1;

struct EightPoints {
    Graph edges[vertex_count][vertex_count]{};
    std::array<Graph, 1u << vertex_count> induced{};
    std::vector<Graph> edges_away_from_zero;
    std::vector<unsigned> fives;
    std::vector<Subsets> five_supersets_of_triples;

    EightPoints() {
        int index = 0;
        for (int a = 0; a < vertex_count; ++a) {
            for (int b = a + 1; b < vertex_count; ++b) {
                Graph edge = Graph{1} << index++;
                edges[a][b] = edges[b][a] = edge;
                if (a != 0) edges_away_from_zero.push_back(edge);
            }
        }
        for (unsigned set = 0; set <= vertex_set; ++set) {
            for (int a = 0; a < vertex_count; ++a) {
                if ((set & (1u << a)) == 0) continue;
                for (int b = a + 1; b < vertex_count; ++b) {
                    if ((set & (1u << b)) != 0) induced[set] |= edges[a][b];
                }
            }
            if (std::popcount(set) == 5) fives.push_back(set);
        }
        for (unsigned set = 0; set <= vertex_set; ++set) {
            if (std::popcount(set) != 3) continue;
            Subsets supersets = 0;
            for (std::size_t i = 0; i < fives.size(); ++i) {
                if ((set & fives[i]) == set) supersets |= Subsets{1} << i;
            }
            five_supersets_of_triples.push_back(supersets);
        }
    }

    Subsets dense_fives(Graph graph) const {
        Subsets dense = 0;
        for (std::size_t i = 0; i < fives.size(); ++i) {
            if (std::popcount(graph & induced[fives[i]]) >= 5)
                dense |= Subsets{1} << i;
        }
        return dense;
    }

    int match_dense_fives(Graph graph, Subsets dense) const {
        std::array<int, 28> matched_to;
        matched_to.fill(-1);
        auto augment = [&](auto&& self, int five, Graph& visited) -> bool {
            Graph options = induced[fives[five]] & ~graph;
            while (options != 0) {
                int pair = std::countr_zero(options);
                Graph bit = Graph{1} << pair;
                options ^= bit;
                if ((visited & bit) != 0) continue;
                visited |= bit;
                if (matched_to[pair] < 0 || self(self, matched_to[pair], visited)) {
                    matched_to[pair] = five;
                    return true;
                }
            }
            return false;
        };
        int matched = 0;
        while (dense != 0) {
            int five = std::countr_zero(dense);
            dense &= dense - 1;
            Graph visited = 0;
            matched += augment(augment, five, visited);
        }
        return matched;
    }

    bool has_required_shape(Graph graph, int edge_count) const {
        for (unsigned small = 0; small <= vertex_set; ++small) {
            if (std::popcount(small) != 3) continue;
            if ((graph & induced[small]) != induced[small]) continue;
            if (std::popcount(graph & induced[vertex_set ^ small]) == edge_count - 3)
                return true;
        }
        return false;
    }
};
}  // namespace

int main() {
    const EightPoints lattice;
    std::cout << "edges checked min_dense at_most_16 at_least_8_safe matching_ok\n";
    for (int edge_count = 12; edge_count <= 14; ++edge_count) {
        std::uint64_t checked = 0, few_dense = 0, enough_safe = 0, matching_ok = 0;
        int min_dense = 56;
        auto check = [&](Graph graph) -> bool {
            ++checked;
            Subsets dense = lattice.dense_fives(graph);
            int dense_count = std::popcount(dense);
            min_dense = std::min(min_dense, dense_count);
            if (dense_count > 16) return true;
            ++few_dense;
            int safe = 0;
            for (Subsets supersets : lattice.five_supersets_of_triples)
                safe += (supersets & dense) == 0;
            if (safe < 8) return true;
            ++enough_safe;
            int non_edges = 28 - edge_count;
            if (lattice.match_dense_fives(graph, dense) < dense_count + non_edges - 16)
                return true;
            ++matching_ok;
            return edge_count < 14 && lattice.has_required_shape(graph, edge_count);
        };
        auto enumerate = [&](auto&& self, int start, int need, Graph graph) -> bool {
            if (need == 0) return check(graph);
            int available = static_cast<int>(lattice.edges_away_from_zero.size());
            for (int i = start; i <= available - need; ++i) {
                if (!self(self, i + 1, need - 1, graph | lattice.edges_away_from_zero[i]))
                    return false;
            }
            return true;
        };
        // Relabel one vertex of at least average degree as 0 and fix its neighbors.
        for (int degree = (2 * edge_count + 7) / 8; degree < vertex_count; ++degree) {
            Graph incident = 0;
            for (int neighbor = 1; neighbor <= degree; ++neighbor)
                incident |= lattice.edges[0][neighbor];
            if (!enumerate(enumerate, 0, edge_count - degree, incident)) {
                std::cerr << "Unexpected graph shape\n";
                return 1;
            }
        }
        if (edge_count == 14 && min_dense <= 16) {
            std::cerr << "The 14-edge monotonicity cutoff did not hold\n";
            return 1;
        }
        std::cout << edge_count << ' ' << checked << ' ' << min_dense << ' '
                  << few_dense << ' ' << enough_safe << ' ' << matching_ok << '\n';
    }
}
