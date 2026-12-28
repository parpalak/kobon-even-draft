// Seam components with delta = 4 around one full fourfold vertex H.
// See section 4 of EXCESS-FOUR-RU.md: the search and why every rejection is safe.
//
//   maps NEIGHBOURS THREADS
//
// Bit i of NEIGHBOURS is set iff the neighbour X_i of H is simple.
// Prints every complete map and, at the end, the number of search nodes.
//
// A vertex is a cyclic word of sectors T (triangle) and N. Half-edge i lies
// between sectors i-1 and i: D between two T, U between two N, S otherwise.
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <thread>
#include <vector>
using namespace std;

const char *WORD[] = {"TTTTTTTT", "TTTN", "TTNN", "TTTTTT", "TTTTTN", "TTNTTN"};
const int TYPES = 6, MAX_VERTICES = 72, MAX_CHAINS = 128;
int degree[TYPES], singles[TYPES], doubles[TYPES], pairs[TYPES];
char kindOf[TYPES][8];
vector<int> starts[TYPES];           // D half-edges up to rotation of the word

// |L|, kappa, half the number of S half-edges at multiple vertices, number of
// D segments with a simple end: formulas (4.1).
const int lines = 14, kappa = 2, needX = 10, needP = 16;
int neighbours;
atomic<long long> nodes{0};

[[noreturn]] void fail(const char *text) { fprintf(stderr, "%s\n", text); exit(2); }

typedef unsigned __int128 Set;
Set bit(int i) { return (Set)1 << i; }
int size(Set s) { return __builtin_popcountll((uint64_t)s) + __builtin_popcountll((uint64_t)(s >> 64)); }

struct Map {
    int n = 0;
    int8_t type[MAX_VERTICES];
    int16_t to[8*MAX_VERTICES];      // half-edge 8v+i, -1 if free

    Map() {}
    Map(const Map &m) { *this = m; }
    Map &operator=(const Map &m) {
        n = m.n;
        memcpy(type, m.type, n);
        memcpy(to, m.to, 8*n*sizeof(to[0]));
        return *this;
    }
    int deg(int h) const { return degree[type[h >> 3]]; }
    char kind(int h) const { return kindOf[type[h >> 3]][h & 7]; }
    char sector(int h) const { return WORD[type[h >> 3]][h & 7]; }
    int turn(int h, int k) const { int d = deg(h); return (h & ~7) | (((h & 7) + k + d) % d); }
    int opposite(int h) const { return turn(h, deg(h)/2); }
    bool simple(int h) const { return deg(h) == 4; }

    int add(int t) {
        if (n == MAX_VERTICES) fail("too many vertices");
        type[n] = t;
        for (int i = 0; i < 8; i++) to[8*n + i] = -1;
        return 8*n++;
    }

    // Join two half-edges. A T sector with two joined sides closes a triangle.
    bool join(int a, int b) {
        if (to[a] >= 0 || to[b] >= 0) return to[a] == b;
        if (a >> 3 == b >> 3 || kind(a) != kind(b)) return false;
        if (sector(a) != sector(turn(b, -1)) || sector(b) != sector(turn(a, -1))) return false;
        if (kind(a) == 'D' && simple(a) && simple(b)) return false;
        to[a] = b, to[b] = a;
        for (int s : {a, turn(a, -1), b, turn(b, -1)}) {
            int t = turn(s, 1);
            if (sector(s) == 'T' && to[s] >= 0 && to[t] >= 0 &&
                !join(turn(to[s], -1), turn(to[t], 1))) return false;
        }
        return true;
    }
};

// 4.2 (a): prescribed types of X_i.
bool ring(const Map &m) {
    for (int i = 0; i < 8; i++)
        if (m.to[i] >= 0 && m.simple(m.to[i]) != (neighbours >> i & 1)) return false;
    return true;
}

// 4.2 (b): sector routes. Every piece of a path with j sectors of H and s ends
// of type S contributes max(0, j - 1 + s); no path joins two simple ends without H.
bool routes(const Map &m) {
    bool seen[8*MAX_VERTICES] = {};
    int total = 0;
    for (int start = 0; start < 8*m.n; start++) {
        if ((start & 7) >= m.deg(start) || m.simple(start) || seen[start] || m.sector(start) != 'T') continue;
        seen[start] = true;
        int j = start < 8, s = 0, p = 0;
        bool cycle = false;
        for (int side : {0, 1}) {
            if (cycle) break;
            for (int node = start, k = side;; k ^= 1) {
                int h = k ? m.turn(node, 1) : node;
                if (m.kind(h) == 'S') { s++; break; }
                int g = m.to[h];
                if (g < 0) break;
                if (m.simple(g)) { p++; break; }
                node = k ? m.turn(g, -1) : g;
                if (seen[node]) { cycle = true; break; }
                seen[node] = true;
                j += node < 8;
            }
        }
        if (!cycle && j == 0 && p == 2) return false;
        total += cycle ? j : max(0, j - 1 + s);
    }
    return total <= kappa;
}

// 4.2 (c): pieces of lines. Two pieces are recorded as different lines if they
// meet, if they meet a third piece at different places, or if one can not grow.
bool lineCount(const Map &m, int *label, int &count) {
    int ends[MAX_CHAINS][2];
    count = 0;
    fill(label, label + 8*m.n, -1);
    for (int h = 0; h < 8*m.n; h++) {
        if ((h & 7) >= m.deg(h) || m.to[h] >= 0 || label[h] >= 0) continue;
        if (count == MAX_CHAINS - 1) fail("too many chains");
        int g = h, last;
        for (;; g = m.to[last]) {
            last = m.opposite(g);
            label[g] = label[last] = count;
            if (m.to[last] < 0) break;
        }
        ends[count][0] = h, ends[count++][1] = last;
    }
    Set met[MAX_CHAINS] = {}, outside[MAX_CHAINS] = {}, differ[MAX_CHAINS];
    for (int v = 0; v < 8*m.n; v += 8) for (int i = 0; i < m.deg(v)/2; i++) {
        int a = label[v + i];
        if (a < 0) return false;                       // closed chain
        for (int j = 0; j < i; j++) {
            int b = label[v + j];
            if (a == b || met[a] >> b & 1) return false;
            met[a] |= bit(b), met[b] |= bit(a);
        }
    }
    for (int h = 0; h < 8*m.n; h++) {                  // third vertex not reached yet
        if ((h & 7) >= m.deg(h) || m.kind(h) != 'D' || m.to[h] < 0) continue;
        int f = m.turn(h, 1), g = m.turn(m.to[h], -1);
        if (m.to[f] >= 0 || m.to[g] >= 0) continue;
        int a = label[f], b = label[g];
        if (a == b || (met[a] | outside[a]) >> b & 1) return false;
        outside[a] |= bit(b), outside[b] |= bit(a);
    }
    auto grows = [&](int h) {                          // may this end be joined later?
        if (m.kind(h) != 'S') return m.kind(h) == 'D';
        int s = m.sector(h) == 'T' ? 1 : -1, d = m.turn(h, s);
        if (m.kind(d) != 'D') return false;
        if (m.to[d] < 0) return true;
        int g = m.turn(m.to[d], s);
        return m.kind(g) == 'D' && m.to[g] < 0;
    };
    Set all = bit(count) - 1;
    bool fixed[MAX_CHAINS];
    for (int a = 0; a < count; a++) fixed[a] = !grows(ends[a][0]) && !grows(ends[a][1]);
    for (int a = 0; a < count; a++) {
        differ[a] = met[a] | outside[a];
        for (int b = 0; b < count; b++)
            if (fixed[a] || fixed[b] || (met[a] & (met[b] | outside[b])) || (outside[a] & met[b])) differ[a] |= bit(b);
        differ[a] &= all & ~bit(a);
    }
    for (int a = 0; a < count && a < 6; a++) {         // greedy sets of different lines
        int found = 1;
        for (Set rest = differ[a]; rest; found++) {
            int best = -1, score = -1;
            for (int b = 0; b < count; b++) if (rest >> b & 1) {
                int value = 200*size(differ[b] & rest) + size(differ[b]);
                if (value > score) score = value, best = b;
            }
            rest &= differ[best];
        }
        if (found > lines) return false;
    }
    return true;
}

// 4.2 (d): the map is plane, N sectors lie in one face, a face without free
// half-edges is a triangle.
bool plane(const Map &m) {
    bool seen[8*MAX_VERTICES] = {};
    int faces = 0, edges = 0, outerFaces = 0;
    for (int h = 0; h < 8*m.n; h++) {
        if ((h & 7) >= m.deg(h)) continue;
        edges += m.to[h] > h;
        if (seen[h]) continue;
        int length = 0, free = 0, open = 0;
        for (int g = h; !seen[g];) {
            seen[g] = true, length++, open += m.sector(g) == 'N';
            if (m.to[g] < 0) free++, g = m.turn(g, -1);
            else g = m.turn(m.to[g], -1);
        }
        faces++, outerFaces += open > 0;
        if (!free && (open || length != 3)) return false;
    }
    return m.n - edges + faces == 2 && outerFaces <= 1;
}

bool possible(const Map &m) {
    int x = 0, p = 0, meetings = 0, count, label[8*MAX_VERTICES];
    for (int v = 0; v < m.n; v++) {
        int t = m.type[v];
        meetings += pairs[t];
        if (degree[t] == 4) p += doubles[t]; else x += singles[t];
    }
    return x <= 2*needX && p <= needP && meetings <= lines*(lines - 1)/2 &&
           ring(m) && routes(m) && plane(m) && lineCount(m, label, count);
}

// All ways to join the free D half-edge h.
vector<Map> choices(const Map &m, int h, size_t limit) {
    vector<Map> result;
    auto attempt = [&](Map next, int g) {
        if (next.join(h, g) && possible(next)) result.push_back(next);
        return result.size() < limit;
    };
    for (int g = 0; g < 8*m.n; g++)
        if ((g & 7) < m.deg(g) && m.to[g] < 0 && m.kind(g) == 'D' && g >> 3 != h >> 3 && !attempt(m, g)) return result;
    for (int t = 1; t < TYPES; t++) for (int i : starts[t]) {
        Map next = m;
        int v = next.add(t);
        if (!attempt(next, v + i)) return result;
    }
    return result;
}

void report(const Map &m) {
    int x = 0, p = 0, count, label[8*MAX_VERTICES];
    for (int v = 0; v < m.n; v++) if (degree[m.type[v]] == 4) p += doubles[m.type[v]]; else x += singles[m.type[v]];
    if (x != 2*needX || p != needP || !lineCount(m, label, count) || count != lines) return;
    string text = "map";
    for (int v = 0; v < m.n; v++) {
        text += string(" ") + WORD[m.type[v]];
        for (int i = 0; i < m.deg(8*v); i++) text += "," + to_string(m.to[8*v + i]);
    }
    puts(text.c_str());
}

// Children of a node: all ways to join one free D half-edge, the one with the
// fewest ways. Half-edges next to joined ones are examined first.
bool expand(const Map &m, vector<Map> &best) {
    nodes++;
    bool have = false;
    for (int joined = 2; joined >= 0; joined--) for (int h = 0; h < 8*m.n; h++) {
        if ((h & 7) >= m.deg(h) || m.to[h] >= 0 || m.kind(h) != 'D') continue;
        if ((m.to[m.turn(h, 1)] >= 0) + (m.to[m.turn(h, -1)] >= 0) != joined) continue;
        vector<Map> next = choices(m, h, have ? best.size() : 1000000);
        if (!have || next.size() < best.size()) best.swap(next), have = true;
        if (best.size() <= 1) return true;
    }
    if (!have) report(m);
    return have;
}

void search(const Map &m) {
    vector<Map> next;
    if (expand(m, next)) for (const Map &child : next) search(child);
}

int main(int argc, char **argv) {
    if (argc != 3) fail("maps NEIGHBOURS THREADS");
    neighbours = atoi(argv[1]);
    for (int t = 0; t < TYPES; t++) {
        string w = WORD[t];
        int d = degree[t] = w.size();
        pairs[t] = d/2*(d/2 - 1)/2;
        vector<string> known;
        for (int i = 0; i < d; i++) {
            char a = w[(i + d - 1) % d], b = w[i];
            char k = kindOf[t][i] = a != b ? 'S' : a == 'T' ? 'D' : 'U';
            singles[t] += k == 'S', doubles[t] += k == 'D';
            string turned = w.substr(i) + w.substr(0, i);
            bool fresh = true;
            for (auto &s : known) fresh &= s != turned;
            if (k == 'D' && fresh) known.push_back(turned), starts[t].push_back(i);
        }
    }
    Map root;
    root.add(0);
    vector<Map> queue{root};                           // split the tree, then share the subtrees
    size_t done = 0;
    while (done < queue.size() && queue.size() - done < 3000) {
        vector<Map> next;
        Map m = queue[done++];
        if (expand(m, next)) queue.insert(queue.end(), next.begin(), next.end());
    }
    atomic<size_t> index{done};
    vector<thread> pool;
    for (int k = 0; k < atoi(argv[2]); k++) pool.emplace_back([&] {
        for (size_t i; (i = index++) < queue.size();) search(queue[i]);
    });
    for (auto &t : pool) t.join();
    printf("nodes %lld\n", (long long)nodes);
}
