using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.PrimeForms.Obstructions;

internal sealed class InertOctantClockDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The clock denominator exponent equals twice the pivot denominator exponent at an inert prime on a locally primitive rational sphere.",
        H("Inert-prime exponents of rational octant clocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("clock-denominator-exponent"),
                DeclarationHandle.Create(
                    "D5/S3/PrimeForms/Obstructions/InertOctantClock.clock_denominator_exponent"),
                H("The clock denominator doubles the pivot denominator exponent"),
                StatementSource.FromAuthor(ClockDenominatorFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write vₚ(n) for padicValNat p n on positive integers. The assumptions "
                        + "require p not to divide a and at least one of i,j,k to be nonzero modulo p. "
                        + "They permit scaling the fraction and the pivot by factors prime to p.")),
                    Paragraph(Text(
                        "By hypothesis a is nonzero modulo p. "
                        + "Reducing the cleared clock equation modulo p gives a²d² = 0, "
                        + "so p divides d. The sphere equation then gives i²+j²+k² = 0 modulo p. "
                        + "If one numerator vanishes modulo p, the other two satisfy u²+v² = 0. "
                        + "If one is nonzero, name it v so that (u/v)² = −1 in the field of "
                        + "residues modulo p. Since p ≡ 3 mod 4, "
                        + "−1 is a nonsquare, so both remaining numerators vanish. This would "
                        + "make all three numerators zero modulo p, contrary to local primitivity. "
                        + "All three numerators are therefore units modulo p.")),
                    Paragraph(Text(
                        "The local hypotheses give a > 0 and exclude d = 0 by the sphere equation. The clock then excludes b = 0. Rearrange the cleared clock as a²d² = b(bk²−2aij). The second factor "
                        + "is positive because a, b and d are positive. Modulo p it equals "
                        + "−2aij, which is nonzero because p is odd and a, i and j are units. "
                        + "The second factor and a each have valuation zero. Taking valuations "
                        + "on both sides gives vₚ(b) = 2vₚ(d).")),
                    Paragraph(Text(
                        "For a reduced clock a/b with p dividing b, coprimality implies p does not divide a. "
                        + "The cleared clock then gives p dividing d. If d is the least denominator, "
                        + "primitivity prevents p from dividing i, j and k together. The local theorem applies.")),
                    Paragraph(Text(
                        "For the octant path from (1,0,0) to (0,1,0) through (x,y,z), "
                        + "the angular length ℓ is arccos(x) + arccos(y). The cosine addition formula and "
                        + "x²+y²+z² = 1 give H = −cos(ℓ) = √(x²y²+z²)−xy, hence "
                        + "H²+2xyH = z². For positive rational H = a/b and "
                        + "(x,y,z) = (i,j,k)/d, multiplying by b²d² gives the displayed "
                        + "clock equation. Since p divides b and a is a unit modulo p, the "
                        + "rational valuation satisfies −vₚ(H) = vₚ(b) = 2vₚ(d). Each pivot "
                        + "coordinate has valuation −vₚ(d) because its numerator is a unit.")),
                    Paragraph(Text(
                        "The pivots (2,2,1)/3 and (22,142,31)/147 both have H = 1/9. For p = 3, "
                        + "their least denominators have exponent one and all their numerators "
                        + "are units modulo three, in agreement with v₃(9) = 2. At H = 1/3, "
                        + "the denominator exponent is one, so a rational pivot would require "
                        + "1 = 2v₃(d), which is impossible. Thus H = 1/3 excludes every "
                        + "rational octant pivot."))),
                DescribeRole.Theorem))));

    private static Formula ClockDenominatorFormula()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var i = F.Id("i");
        var j = F.Id("j");
        var k = F.Id("k");
        var d = F.Id("d");
        var p = F.Id("p");
        var sphere = Equal(Add(Add(Square(i), Square(j)), Square(k)), Square(d));
        var clockCrossTerm = Multiply(Multiply(Multiply(Multiply(Num(2), i), j), a), b);
        var clock = Equal(
            Add(Multiply(Square(a), Square(d)), clockCrossTerm),
            Multiply(Square(k), Square(b)));

        var hypotheses = Conjoin(
            new Formula.Not(Parenthesized(Divides(p, a))),
            new Formula.Not(Parenthesized(Conjoin(Divides(p, i), Divides(p, j), Divides(p, k)))),
            Apply(Qualified("Nat", "Prime"), p),
            Equal(new Formula.Modulo(p, Num(4)), Num(3)),
            Divides(p, b),
            sphere,
            clock);
        var conclusions = Conjoin(
            Divides(p, d),
            new Formula.Not(Parenthesized(Divides(p, i))),
            new Formula.Not(Parenthesized(Divides(p, j))),
            new Formula.Not(Parenthesized(Divides(p, k))),
            Equal(Valuation(p, b), Multiply(Num(2), Valuation(p, d))));

        return Disp(new Formula.BindMany(FormulaQuantifier.ForAll,
            [Natural("a"), Natural("b"), Natural("i"), Natural("j"), Natural("k"), Natural("d"), Natural("p")],
            new Formula.Logic(Parenthesized(hypotheses), FormulaLogicOperator.Implies,
                Parenthesized(conclusions))));
    }

    private static Formula.BoundVariable Natural(string name) =>
        new(FormulaIdentifier.Create(name), Seq(Mathbb, Grp(F.Id("N"))));

    private static Formula Qualified(string owner, string member) =>
        Seq(Operatorname, Grp(F.Id(owner)), Dot, Operatorname, Grp(F.Id(member)));

    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Square(Formula value) => new Formula.Power(value, Num(2));

    private static Formula Divides(Formula divisor, Formula value) =>
        new Formula.Relation(divisor, FormulaRelationOperator.Divides, value);

    private static Formula Valuation(Formula prime, Formula value) =>
        Apply(F.Id("padicValNat"), prime, value);

    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);

    private static Formula Conjoin(params Formula[] clauses)
    {
        Formula conjunction = clauses[^1];
        for (var index = clauses.Length - 2; index >= 0; index--)
            conjunction = new Formula.Logic(clauses[index], FormulaLogicOperator.And, conjunction);
        return conjunction;
    }
}
