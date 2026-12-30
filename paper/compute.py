"""Exact one-period test of the premium normalization."""
from fractions import Fraction as F
from ouropen_emit import Emitter

out = Emitter()
u, rate, strike = F(2), F(5, 4), F(2)
q = (rate - 1 / u) / (u - 1 / u)
expiry = (q * max(strike - u, 0) + (1 - q) * (strike - 1 / u)) / rate
now = strike - 1
out.check('fair', q == F(1, 2))
out.check('positive', now > expiry and expiry == F(3, 5))
out.emit('premium', str(now - expiry), note='Exact one-period premium')
out.save()
