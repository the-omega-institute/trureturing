using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.FixedPoints;

internal sealed class CyclicFiniteChainExactPeriodsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact least-period and orbit counts on the valid periodic restriction of cyclic finite chains.",
        H("Exact Periods of Cyclic Finite Chains"),
        Blocks(
            Paragraph(Text("On the valid periodic restriction, return times and least periods agree with those under the original tick. Apply OrbitCounting.fixed_count_divisor_sum and OrbitCounting.delta_fixed_count to this finite restricted self-map and substitute the corresponding fixed-iterate count sequence.")),
            Paragraph(Text("If F(t) is the fixed-iterate count, the exact-period count N(h) is the sum of μ(h/d)F(d) over the divisors d of h, evaluated in the integers. The orbit quotient identifies configurations with the same forward cycle. The quotient is equivalent to the range of the periodic-orbit map. OrbitCounting.multiplicity_eq_orbit_card and OrbitCounting.stratum_card identify its cardinality with the cycle multiplicity and give N(h) = h times that cardinality.")),
            Describe.Lean(
                DescribeId.Create("even-exact-period-count"),
                DeclarationHandle.Create("D5/S1/FixedPoints/CyclicFiniteChainExactPeriods.even_exact_period_count"),
                H("Order-preserving edges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For k sites and r equilibrium labels, substitute F(t) = r^gcd(k,t). The integer sum counts labeled configurations of least period h and equals h times the number of their orbits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("odd-exact-period-count"),
                DeclarationHandle.Create("D5/S1/FixedPoints/CyclicFiniteChainExactPeriods.odd_exact_period_count"),
                H("A single reversing seam"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For r periodic labels, set g = gcd(2k,t). When g divides k, F(t) is one for odd r and zero for even r. Otherwise F(t) is r^(g/2). The same integer sum counts labeled configurations of least period h and equals h times the number of their orbits."))),
                DescribeRole.Theorem),
            Paragraph(Text("For Boolean identity and negation edges, r = 2 and the odd-parity midpoint contribution vanishes. The least-period and orbit counts specialize to the Boolean circuit formulas of Demongeot, Noual and Sené, Combinatorics of Boolean automata circuits dynamics, DOI 10.1016/j.dam.2011.11.005, as summarized in Theorem 4 of arXiv:2204.10686.")))));
}
