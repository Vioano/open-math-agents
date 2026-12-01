// Exact Bellman verification of the proposed distance on the infinite bar net.
// Run from the directory containing the voltage edge list named "edges".
// Usage: verify <prepared fan> <output histogram> [positive cap, default 2]
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Point = std::array<int, 3>;
constexpr int states = 48;
constexpr int origin_state = 4;  // State 5 in the one-based Systre key.

int dot(const Point& left, const Point& right) {
    return left[0]*right[0] + left[1]*right[1] + left[2]*right[2];
}

Point add(Point a, const Point& b) {
    for (int j = 0; j < 3; ++j) a[j] += b[j];
    return a;
}

struct Box {
    Point radius;
    int width, plane, volume;
    explicit Box(const Point& r) : radius(r), width(2*r[0]+1),
        plane(width*(2*r[1]+1)), volume(plane*(2*r[2]+1)) {}
    bool contains(const Point& p) const {
        for (int j=0; j<3; ++j) if (std::abs(p[j]) > radius[j]) return false;
        return true;
    }
    int index(const Point& p) const {
        return p[0]+radius[0] + width*(p[1]+radius[1]) + plane*(p[2]+radius[2]);
    }
    Point point(int i) const {
        return {i%width-radius[0], i%plane/width-radius[1], i/plane-radius[2]};
    }
};

struct Edge { int endpoint; Point shift; };
using Graph = std::array<std::vector<Edge>, states>;
struct Ray { Point vector; int cost, variation; };
struct Cone { int determinant; Point ray_ids; std::array<Point,3> rows; };
struct Fan { std::vector<Ray> rays; std::vector<Cone> cones; };

Graph read_graph() {
    std::ifstream source("edges");
    Graph graph;
    int u, v, x, y, z;
    while (source >> u >> v >> x >> y >> z) {
        graph.at(u-1).push_back({v-1, {x,y,z}});
        graph.at(v-1).push_back({u-1, {-x,-y,-z}});
    }
    for (const auto& edges : graph) {
        if (edges.size() != 4) throw std::runtime_error("expected a four-regular graph");
    }
    return graph;
}

Fan read_fan(const char* file) {
    std::ifstream source(file);
    int ray_count, cone_count;
    if (!(source >> ray_count >> cone_count) || ray_count != 66 || cone_count != 128)
        throw std::runtime_error("incorrect fan dimensions");
    Fan fan;
    fan.rays.resize(ray_count);
    fan.cones.resize(cone_count);
    for (auto& ray : fan.rays) {
        for (int& v : ray.vector) source >> v;
        source >> ray.cost >> ray.variation;
    }
    for (auto& cone : fan.cones) {
        source >> cone.determinant;
        for (int& i : cone.ray_ids) source >> i;
        for (auto& row : cone.rows) for (int& v : row) source >> v;
    }
    if (!source) throw std::runtime_error("incomplete input");
    return fan;
}

Box enclose(const Fan& fan, int cap, bool test) {
    Point radius{};
    for (const Cone& cone : fan.cones) for (int axis=0; axis<3; ++axis) {
        for (int sign : {-1, 1}) {
            int bound = 0;
            for (int i : cone.ray_ids) {
                const Ray& ray = fan.rays[i];
                const int upper = test ? cap + 1 + ray.variation : cap;
                bound += upper * std::max(0, sign*ray.vector[axis]);
            }
            radius[axis] = std::max(radius[axis], bound);
        }
    }
    // One-cell margin contains every neighbour of a test center.
    // The five-cell margin supplies a provisional table; Bellman verifies it.
    for (int& v : radius) v += test ? 1 : 5;
    return Box(radius);
}

std::vector<int> bfs(const Graph& graph, const Box& box) {
    const int root = states*box.index({0,0,0}) + origin_state;
    std::vector<int> distance(states*box.volume, -1), queue{root};
    distance[root] = 0;
    for (std::size_t next=0; next<queue.size(); ++next) {
        const int current = queue[next];
        const Point p = box.point(current/states);
        for (const Edge& e : graph[current % states]) {
            const Point q = add(p, e.shift);
            if (!box.contains(q)) continue;
            const int destination = states*box.index(q) + e.endpoint;
            if (distance[destination] >= 0) continue;
            distance[destination] = distance[current]+1;
            queue.push_back(destination);
        }
    }
    return distance;
}

struct Lift { int anchor, cost; bool test; };
using Histogram = std::map<std::array<int,4>,int>;

Lift fold(const Point& p, const Fan& fan, int cap, const Box& anchors,
          const std::vector<int>& distance, Histogram& histogram) {
    for (const Cone& cone : fan.cones) {
        Point numerator;
        for (int j=0; j<3; ++j) numerator[j] = dot(cone.rows[j], p);
        if (*std::min_element(numerator.begin(), numerator.end()) < 0) continue;
        Point base = p;
        int cost = 0, free_count = 0;
        bool test = true;
        std::array<int,4> term{};
        for (int j=0; j<3; ++j) {
            const Ray& ray = fan.rays.at(cone.ray_ids[j]);
            const int det = cone.determinant;
            if (numerator[j] > det*(cap + 1 + ray.variation)) test = false;
            if (numerator[j] > det*(cap-1)) term[free_count++] = ray.cost;
            const int shift = std::max(0, (numerator[j]+det-1)/det - cap);
            cost += shift * ray.cost;
            for (int a=0; a<3; ++a) base[a] -= shift*ray.vector[a];
        }
        if (!anchors.contains(base)) throw std::runtime_error("anchor out of bounds");
        const int anchor = states*anchors.index(base);
        if (cost == 0) {
            std::sort(term.begin(), term.begin()+3);
            for (int state=0; state<states; ++state) {
                term[3] = distance.at(anchor+state);
                if (term[3] < 0) throw std::runtime_error("missing anchor distance");
                ++histogram[term];
            }
        }
        return {anchor, cost, test};
    }
    throw std::runtime_error("point outside fan");
}

int main(int argc, char** argv) {
    if (argc < 3 || argc > 4) return 2;
    const int cap = argc==4 ? std::stoi(argv[3]) : 2;
    if (cap < 1 || cap > 4) return 2;
    const Graph graph = read_graph();
    const Fan fan = read_fan(argv[1]);
    const Box anchors = enclose(fan, cap, false), region = enclose(fan, cap, true);
    const auto distances = bfs(graph, anchors);
    std::vector<Lift> lifts;
    Histogram histogram;
    for (int i=0; i<region.volume; ++i)
        lifts.push_back(fold(region.point(i), fan, cap, anchors, distances, histogram));
    const int origin = region.index({0,0,0});
    long long checked = 0, failed = 0;
    for (int i=0; i<region.volume; ++i) {
        const Lift l = lifts[i];
        if (!l.test) continue;
        const Point p = region.point(i);
        for (int s=0; s<states; ++s) {
            ++checked;
            const int value = l.cost + distances[l.anchor+s];
            int best = 1000000000;
            for (const Edge& e : graph[s]) {
                const Point q = add(p,e.shift);
                if (!region.contains(q)) throw std::runtime_error("neighbour out of bounds");
                const Lift tail = lifts[region.index(q)];
                best = std::min(best, 1 + tail.cost + distances[tail.anchor+e.endpoint]);
            }
            const bool ok = (i==origin && s==origin_state)
                ? value==0 && best>0 : value>0 && value==best;
            if (!ok) ++failed;
        }
    }
    std::cout << "cap " << cap << ", checked " << checked << ", failures " << failed << "\n";
    if (failed) return 1;
    std::ofstream output(argv[2]);
    for (const auto& [term, multiplicity] : histogram) {
        for (int v : term) output << v << ' ';
        output << multiplicity << '\n';
    }
    return output ? 0 : 2;
}
