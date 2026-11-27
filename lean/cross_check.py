"""Compare the formula to exact signed counts via a prefix automaton."""

from itertools import product


def predicted_first_hit(word):
    periods = [
        shift
        for shift in range(1, len(word) + 1)
        if word[shift:] == word[: len(word) - shift]
    ]
    p = periods[0]
    r = next((shift for shift in periods if shift % p), None)
    return None if r is None else len(word) + p + r


def signed_counts(word, limit):
    transitions = []
    for length in range(len(word)):
        targets = []
        for bit in "01":
            extended = word[:length] + bit
            targets.append(
                max(size for size in range(len(word) + 1) if extended.endswith(word[:size]))
            )
        transitions.append(targets)

    states = [1] + [0] * (len(word) - 1)
    yield 1
    for _ in range(limit):
        next_states = [0] * len(word)
        for length, weight in enumerate(states):
            for bit, target in enumerate(transitions[length]):
                if target < len(word):
                    next_states[target] += weight if bit == 0 else -weight
        states = next_states
        yield sum(states)


def main():
    words_checked = cases_with_imbalance = 0
    for m in range(1, 10):
        for bits in product("01", repeat=m):
            word = "".join(bits)
            counts = list(signed_counts(word, 3 * m + 2))
            actual = next((n for n, value in enumerate(counts) if abs(value) >= 2), None)
            assert predicted_first_hit(word) == actual, (word, actual)
            if actual is not None:
                assert abs(counts[actual]) == 2, (word, counts[actual])
                cases_with_imbalance += 1
            words_checked += 1

    counts = list(signed_counts("01001", 13))
    direct = [0, 0]
    for bits in product("01", repeat=13):
        word = "".join(bits)
        if "01001" not in word:
            direct[word.count("1") % 2] += 1
    assert counts[13] == direct[0] - direct[1] == 2
    print(f"Checked {words_checked} patterns of lengths 1..9 through n=3m+2.")
    print(f"Observed {cases_with_imbalance} first imbalances, each of magnitude 2.")
    print(f"01001 at n=13, directly counted even and odd: {direct}.")


if __name__ == "__main__":
    main()
