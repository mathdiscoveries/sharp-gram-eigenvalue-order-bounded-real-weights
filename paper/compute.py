"""Evaluate the four rounded constants and the side conditions of the proof."""

from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal
import math

from ouropen_emit import Emitter


def rounded(value, power, mode):
    """The value as a multiple of ten to the given power, two decimals."""
    return Decimal(value / 10.0**power).quantize(Decimal('0.01'), mode)


def side_conditions(ell):
    """Slack, in logarithms, of each bound used for n = exp(ell)."""
    log = math.log
    return {
        'short': ell * 9 / 20 - log(64) - log(ell) / 2,
        'shift': ell * (1 / 2 - 1 / 10 - 1 / 3) - log(2 * math.sqrt(128)) -
        log(ell) / 2,
        'threshold': ell / 6 - log(8) - log(ell) / 2,
        'deviation': 2 * (2 * math.sqrt(ell) - 1)**2 - 4 * ell,
        'far': ell * 3 / 20 + log(1e6 / 15) - 2 * log(ell),
        'small spread': ell / 20 + log(1e6 / 60) - 2 * log(ell),
        'off': ell * 7 / 2 - log(25) - 2 * log(ell),
    }


def main():
    out = Emitter()
    # Lower bound: tau a = 40 r^2 / sqrt(pi n) and tau = 10 r.
    lower = (1 / 2 / (4 * math.pi**2) / 16 / 25**4 * (2 / 3) * 40 /
             math.sqrt(math.pi))
    out.check('lower constant', lower > 3e-8, str(lower))
    out.check('fourth power of the sine', math.sin(1)**4 > 1 / 2)
    out.check('product', (1 - 3 / 8)**2 > 1 / 4)
    low = rounded(lower, -8, ROUND_FLOOR)
    out.emit('lowerConst', str(low), tex=rf'{low}\cdot10^{{-8}}',
             note='Constant of the lower bound, rounded down')

    # Upper bound: the integrals over the frequencies.
    zeta3 = 1.2020569031595943
    first = 2 * 88 * 40**3
    second = 11 * zeta3 * 40**3 * 27 * math.exp(-3)
    out.check('frequency integral', first + second < 1.25e7,
              str(first + second))
    out.check('kernel row', 2 * math.sqrt(math.pi) * math.exp(1 / 8) < 5)
    out.check('multiplier', (2 * math.sin(1 / 2))**2 > 0.9)
    upper = 2 / math.pi**2 * (1 + 2 / 0.9 * (1.25e8 + 1e6 + 1))
    out.check('upper constant', upper < 0.75e8, str(upper))
    up = rounded(upper, 7, ROUND_CEILING)
    out.emit('upperNeuron', str(up), tex=rf'{up}\cdot10^7',
             note='Constant of the single-neuron bound, rounded up')
    # The elementary bound of order n^(-1/2) and where the theorem beats it.
    limit = 16 / 3 * math.sqrt(2 / math.pi)
    cap = rounded(limit, 0, ROUND_CEILING)
    out.check('elementary constant', limit < float(cap), str(limit))
    out.emit('capConst', str(cap), tex=str(cap),
             note='Constant of the elementary bound, rounded up')
    cross = int(math.sqrt(0.75e8 / float(cap)) // 10 * 10)
    out.check('crossover', 0.75e8 / cross**2 > float(cap), str(cross))
    out.emit('crossover', str(cross), tex=str(cross),
             note='Value of log n that the comparison needs, rounded down')
    for name, slack in side_conditions(100.0).items():
        out.check('at the least dimension: ' + name, slack > 0, str(slack))
    out.save()


if __name__ == '__main__':
    main()
