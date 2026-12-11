"""Compare the Python constructor with the independent inventory observation formula."""
from fractions import Fraction as F
import json
import random

from compress import compress


def observed_weights(stores, knots):
    stock = [sum(min(energy, power * b) for energy, power in stores) for b in knots]
    slopes = [(h1 - h0) / (b1 - b0)
              for b0, b1, h0, h1 in zip(knots, knots[1:], stock, stock[1:])]
    return [a - b for a, b in zip(slopes, slopes[1:] + [F(0)])]


def run():
    seed = 24981445
    rng = random.Random(seed)
    tested = 0
    for T in (1, 2, 3, 4, 7, 11, 24):
        for g in map(F, ("1/100", "1/3", "49/100", "1/2")):
            knots = [F(0)]
            for _ in range(T):
                knots.append(1 + g * knots[-1])
            for _ in range(16):
                stores = []
                for _ in range(rng.randrange(18)):
                    power = F(rng.randrange(9), rng.randrange(1, 9))
                    j = rng.randrange(1, T + 1)
                    ratio = rng.choice((F(0), F(1, 73), F(1, 2), F(72, 73), F(1)))
                    duration = knots[j-1] + ratio * (knots[j] - knots[j-1])
                    energy = rng.choice((power * duration, power * duration, F(100)))
                    stores.append((energy, power))
                replacement, actual_knots, actual_weights = compress(T, g, stores)
                target = observed_weights(stores, knots)
                if actual_knots != knots[1:] or actual_weights != target:
                    raise AssertionError((T, g, stores, actual_weights, target))
                if observed_weights(replacement, knots) != target:
                    raise AssertionError((T, g, stores, replacement))
                if any(energy <= 0 or power <= 0 for energy, power in replacement):
                    raise AssertionError(replacement)
                tested += 1
    return {"seed": seed, "fraction_fleets": tested, "original_and_output_weights_match": True}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
