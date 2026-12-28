// Find candidate seam films on a horizontally periodic strip. Lean checks
// the resulting block and cap, including all seams, from the initial pictures.
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>

struct Signal {
    int y, x, bit;
};

int main() {
    int rule, w, h, period, cap, count;
    if (!(std::cin >> rule >> w >> h >> period >> cap >> count)) return 1;
    std::vector<Signal> signals(count);
    for (auto &s : signals) std::cin >> s.y >> s.x >> s.bit;
    std::vector<std::string> tile(h + cap);
    for (auto &row : tile) {
        if (!(std::cin >> row) || int(row.size()) != w) return 1;
    }

    // Two rows of three blocks above the three caps. The second row of
    // blocks is the one whose upper and lower seams we compare.
    const int width = 3 * w, height = 2 * h + cap, size = width * height;
    auto index = [&](int x, int y) { return y * width + (x + width) % width; };
    std::vector<int> background(size);
    std::vector<std::array<int, 4>> neighbors(size);
    for (int y = 0; y < height; ++y) {
        for (int x = 0; x < width; ++x) {
            const int i = index(x, y);
            background[i] = tile[y < h ? y : y - h][x % w] == '#';
            neighbors[i] = {index(x - 1, y), index(x + 1, y),
                            index(x, std::max(0, y - 1)), index(x, std::min(height - 1, y + 1))};
        }
    }
    auto next = [&](const std::vector<int> &a, int i) {
        const auto &n = neighbors[i];
        int k = a[n[0]] + a[n[1]] + a[n[2]] + a[n[3]];
        // Two opposite live neighbors and two adjacent ones have distinct bits.
        if (k > 2 || (k == 2 && a[n[0]] == a[n[1]])) ++k;
        return (rule >> (6 * a[i] + k)) & 1;
    };
    for (int i = width; i < size; ++i) {
        if (next(background, i) != background[i]) {
            std::cerr << "Unstable background at " << i % width << " " << i / width << '\n';
            return 2;
        }
    }

    std::vector<int> stamp(size, -1);
    for (int mask = 0; mask < 8; ++mask) {
        auto a = background;
        std::vector<int> changed, active, previous, current;
        for (int j = 0; j < 3; ++j) {
            if ((mask >> j) & 1) {
                for (auto s : signals) {
                    int i = index(j * w + s.x, h + s.y);
                    a[i] = s.bit;
                    changed.push_back(i);
                }
            }
        }

        // Emit changed bits of the two-cell seams in Shape's padded coordinates.
        auto record = [&](int i, int t) {
            int x = i % width, y = i / width;
            if (x == width - 1) x = -1;
            auto emit = [&](char seam, int origin) {
                int bit = (y - origin + 1) * (w + 2) + x + 1;
                std::cout << mask << ' ' << t << ' ' << seam << ' ' << bit << ' ' << a[i] << '\n';
            };
            if (x <= 0 && y >= h) {
                if (y < 2 * h) emit('V', h);
                else emit('C', 2 * h);
            }
            if (0 <= x && x < w) {
                if (y == h - 1 || y == h) emit('U', h);
                if (y == 2 * h - 1 || y == 2 * h) emit('D', 2 * h);
            }
        };
        for (int i = 0; i < size; ++i) {
            if (a[i]) record(i, 0);
        }
        int settled = 0;
        for (int t = 1; t <= 2 * period; ++t) {
            // Only cells adjacent to a change (or changed themselves) need
            // recomputation. Compute the entire update before flipping bits.
            active.clear();
            auto add = [&](int i) {
                int tick = 2 * period * mask + t;
                if (stamp[i] != tick) {
                    stamp[i] = tick;
                    active.push_back(i);
                }
            };
            for (int i : changed) {
                add(i);
                for (int j : neighbors[i]) add(j);
            }
            changed.clear();
            for (int i : active) {
                if (a[i] != next(a, i)) changed.push_back(i);
            }
            current.clear();
            for (int i : changed) {
                a[i] ^= 1;
                record(i, t);
                if (i / width >= h && i % width < w) current.push_back(i);
            }
            // Equal sets of flips on consecutive ticks indicate period two.
            std::sort(current.begin(), current.end());
            if (current != previous) settled = t;
            previous.swap(current);
        }
        std::cout << mask << ' ' << settled << " L\n";
    }
}
