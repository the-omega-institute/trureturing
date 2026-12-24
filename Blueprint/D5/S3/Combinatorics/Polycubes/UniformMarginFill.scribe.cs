using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class UniformMarginFillDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Polycubes/UniformMarginFill.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common margin gap gives the exact fill score and shift law at every width.",
        H("Fill Times at a Uniform Margin Gap"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("uniform-margin-profile"),
                DeclarationHandle.Create(Module + "uniform_margin_profile"),
                H("Exact score, first tick and affine shifts"),
                StatementSource.FromAuthor(Profile()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a wall-free rectangular whole-source model in dimension d with natural left "
                        + "and right margins and bilateral axis set B of size k. The nearest coarse distance "
                        + "D is at least k and the aligned feasible sign family is nonempty. Assume the "
                        + "absolute margin gap is the same on every bilateral axis. A positive sign "
                        + "chooses the larger margin, with the right margin chosen at a tie. One-sided "
                        + "capacities stay in the feasibility threshold.")),
                    Paragraph(Text(
                        "The radius is r and the width is r plus one. Write g for the common gap and H for "
                        + "twice D minus the baseline capacity, with both margins counted on bilateral "
                        + "axes and twice the available margin counted on one-sided axes. MinCount(q) "
                        + "means q is the least integer j from zero through k for which g times (twice j "
                        + "minus k) is at least H. Write c for twice q minus k. P(r) "
                        + "is the largest feasible-sign minimum dot product on the full parity grid. "
                        + "The function Score(r) is c times r for nonnegative c, and c times the "
                        + "remainder of r modulo two for negative c.")),
                    Paragraph(Text(
                        "The tick function F(r) is D plus r times (D minus k plus q) when "
                        + "c is nonnegative. When c is negative, it is D plus the product of the quotient "
                        + "of r by two and (twice D minus k), plus the product of the remainder of r modulo "
                        + "two and (D minus k plus q). Fill(r,n) means some whole-source family in the "
                        + "rectangle with nearest coarse distance exactly D fills at width r plus one by tick n.")),
                    Paragraph(Text(
                        "Affine(s,a,m) means F(r+s) equals F(r)+a for every radius r at least m. "
                        + "Gain(s,a) requires the gain a to equal the product of s and (D minus k plus q) "
                        + "for nonnegative c. For negative c it requires an even shift s and the gain a "
                        + "to equal the product of half the shift and (twice D minus k). In both cases the "
                        + "condition is independent of m. Thus admissible positive shifts work from width one.")),
                    Paragraph(Text(
                        "A uniform gap makes feasibility a threshold on the count of positive signs. "
                        + "At a nonnegative ordered optimal probe, use a feasible sign positive on the "
                        + "first q coordinates. A separating value between the prefix and suffix gives "
                        + "an upper bound of c times that value. If the suffix is empty, use the upper "
                        + "grid endpoint. The lowest nonnegative grid coordinate is the remainder of r "
                        + "modulo two. The sign of c selects the bounding endpoint, and a constant probe "
                        + "at that endpoint attains the bound. Substitution into the exact timing inequality "
                        + "gives F(r). When c is negative, consecutive increments alternate between "
                        + "D minus k plus q and D minus q, which differ. An odd shift therefore has "
                        + "different gains on the two parities even arbitrarily far along the tail."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Profile()
    {
        var q = F.Id("q");
        var r = F.Id("r");
        var n = F.Id("n");
        var shift = F.Id("s");
        var gain = F.Id("a");
        var onset = F.Id("m");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        return Disp(new Formula.Aligned([
            Seq(Exists, Sp, q, Sp, InMacro, Sp, naturals, Comma, Sp, Apply("MinCount", q), Sp, Land),
            Seq(Open, Forall, Sp, r, Sp, InMacro, Sp, naturals, Comma, Sp,
                Apply("P", r), Sp, Eq, Sp, Apply("Score", r), Close, Sp, Land),
            Seq(Open, Forall, Sp, r, Comma, Sp, n, Sp, InMacro, Sp, naturals, Comma, Sp,
                Apply("Fill", r, n), Sp, Leftrightarrow, Sp, Apply("F", r), Sp, Le, Sp, n, Close, Sp, Land),
            Seq(Open, Forall, Sp, shift, Comma, Sp, gain, Comma, Sp, onset, Sp, InMacro, Sp, naturals,
                Comma, Sp, Apply("Affine", shift, gain, onset), Sp, Leftrightarrow, Sp,
                Apply("Gain", shift, gain), Close)
        ]));
    }
}
