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
                Blocks(Paragraph(Text("The coefficient of x to the power n in F is b₂(n), "
                    + "the nth term of Ding’s dual indicator recurrence at modulus 2, cast into "
                    + "the rationals. In Lean this sequence is b 1, indexed by the exponent in 2¹."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-homogeneous-mahler-order"),
                DeclarationHandle.Create(Prefix + "HasHomogeneousMahlerOrder"),
                H("Homogeneous order with polynomial coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A relation of order k is a zero sum of the terms "
                    + "pᵢ(x) F(x^(2^i)) for i from 0 through k in the rational formal power "
                    + "series ring. The pᵢ are rational polynomials and only pₖ is required to "
                    + "be nonzero. Embed rational functions in the formal Laurent series field "
                    + "at x = 0. Multiplication by a common nonzero polynomial denominator "
                    + "preserves the order and gives a polynomial relation. Every polynomial "
                    + "relation also holds in the Laurent series field."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-modulus-two-cofactor-operator"),
                DeclarationHandle.Create(Prefix + "modulusTwoOperator"),
                H("The operator from maximal minors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At a common substitution level, six rows express the six "
                    + "dilations of F in terms of the five coordinates at x^32. Deleting row i "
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
                        + "that set is at least five. This settles the minimal-equation clause for b₂ "
                        + "in Section 13, Question 5 of Ding’s arXiv:2612.17056v2. The other minimal "
                        + "equations and the transcendence and algebraic independence clauses are open "
                        + "in this formalization. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1")),
                    Paragraph(Text("Two constraints propagate under x ↦ x² and their constant "
                        + "terms vanish. They reduce the seven digit coordinates to a vector U "
                        + "satisfying U(x) = N(x) U(x²). The entries of N have degree at most "
                        + "three and its determinant is 2x⁴(1 + x + x²).")),
                    Paragraph(Text("A nonzero polynomial row annihilating U stays nonzero after "
                        + "multiplication by N. Each even or odd coefficient section of the product "
                        + "annihilates U and has degree bound floor((D + 3)/2) when the original row "
                        + "has bound D. This lowers every bound above three. The twenty coefficient "
                        + "tests for rows of degree at most three have determinant −98304, which "
                        + "excludes the remaining relations. For the residue-class section operation, "
                        + "see Chyzak, Dreyfus, Dumas and Mezzarobba, arXiv:1612.05518v2, §4, "
                        + "Lemma 4.1. https://arxiv.org/pdf/1612.05518v2")),
                    Paragraph(Text("The same coefficient splitting modulo sixteen transfers "
                        + "independence to U(x^16). The first five observation rows have determinant "
                        + "6 at x = 1, so the first five dilations of F are independent. The six "
                        + "rows used for the cofactor operator give the relation of order five."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ding-2026-dual-indicator-mahler-order-modulus-two"),
                    ResolutionKind.Proved)))));
}
