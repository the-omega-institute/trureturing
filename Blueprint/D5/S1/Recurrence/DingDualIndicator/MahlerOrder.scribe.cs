using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingDualIndicatorMahlerOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/MahlerOrder.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026metaautomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The modulus-two dual indicator series has least homogeneous 2-Mahler order five.",
        H("The Mahler order of Ding’s modulus-two dual indicator series"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ding-modulus-two-series"),
                DeclarationHandle.Create(Prefix + "modulusTwoSeries"),
                H("The ordinary generating series"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coefficient of x to the power n in F is b(1,n), "
                    + "the nth term of Ding’s dual indicator recurrence at modulus 2, cast into "
                    + "the rationals. The residue-block digit transitions describe all its coefficients."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-homogeneous-mahler-order"),
                DeclarationHandle.Create(Prefix + "HasHomogeneousMahlerOrder"),
                H("Homogeneous order with polynomial coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A relation of order k is a zero sum of the terms "
                    + "pᵢ(x) F(x^(2^i)) for i from 0 through k, with pₖ nonzero. "
                    + "The pᵢ are rational polynomials. Multiplying by a common denominator "
                    + "preserves the last nonzero coefficient and gives the equivalent order "
                    + "problem over the rational function field."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-modulus-two-cofactor-operator"),
                DeclarationHandle.Create(Prefix + "modulusTwoOperator"),
                H("The operator from maximal minors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At a common substitution level, six rows express the six "
                    + "dilations of F in terms of the five reduced coordinates. Deleting row i "
                    + "and taking its five-by-five determinant with sign (−1)^i gives pᵢ. "
                    + "The last coefficient evaluates to −36 at x = 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-homogeneous-mahler-orders"),
                DeclarationHandle.Create(Prefix + "homogeneousMahlerOrders"),
                H("The set of homogeneous orders"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The set contains each natural number for which a "
                    + "homogeneous relation of that order exists for the given series."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-modulus-two-exact-mahler-order"),
                DeclarationHandle.Create(Prefix + "ding_q5_modulus_two"),
                H("The least order is five"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The set of homogeneous orders contains five. Every member of "
                        + "that set is at least five. This settles the modulus-two case of Section 13, "
                        + "Question 5 in arXiv:2612.17056v2.")),
                    Paragraph(Text("Two constraints propagate under x ↦ x² and their constant "
                        + "terms vanish. They reduce the seven digit coordinates to a vector U "
                        + "satisfying U(x) = N(x) U(x²). The entries of N have degree at most "
                        + "three and its determinant is 2x⁴(1 + x + x²).")),
                    Paragraph(Text("A nonzero polynomial row annihilating U stays nonzero after "
                        + "multiplication by N. Its even and odd coefficient sections each "
                        + "annihilate U and lower every degree bound above three. The twenty "
                        + "coefficient tests through degree three have determinant −98304, "
                        + "which excludes the remaining relations.")),
                    Paragraph(Text("The same coefficient splitting modulo sixteen transfers "
                        + "independence to U(x^16). The first five observation rows have determinant "
                        + "6 at x = 1, so the first five dilations of F are independent. The six "
                        + "rows used for the cofactor operator give the relation of order five."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ding-2026-dual-indicator-mahler-order-modulus-two"),
                    ResolutionKind.Proved)))));
}
