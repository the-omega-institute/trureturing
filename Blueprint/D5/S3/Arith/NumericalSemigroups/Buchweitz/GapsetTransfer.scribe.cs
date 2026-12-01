using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups.Buchweitz;

internal sealed class BuchweitzGapsetTransferDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/NumericalSemigroups/Buchweitz/GapsetTransfer";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/eliahou2023buchweitz");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reflection realizes a fringe and interval as a depth-two gapset and computes its signed excess.",
        H("From a fringe and interval to a numerical-semigroup gapset"),
        Blocks(
            Describe.Lean(DescribeId.Create("beta"), DeclarationHandle.Create(Module + ".beta"),
                H("The signed Buchweitz excess"), StatementSource.FromAuthor(Excess()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a finite set G of natural numbers, nG contains the sums of exactly n elements of G with repetition allowed. The count is a cardinality and the excess arithmetic is in the integers. Definition 1.1 uses n ≥ 1. [Definition 1.1](https://arxiv.org/pdf/2011.09187v2#page=2)"))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("buchweitz-set"), DeclarationHandle.Create(Module + ".buchweitzSet"),
                H("Positive support from index two"), StatementSource.FromAuthor(Support()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The original threshold is at least one, which is strict positivity for an integer. [Notation 1.2](https://arxiv.org/pdf/2011.09187v2#page=2)"))),
                DescribeRole.Definition),
            Node("truncatedFringe", "The truncated iterated sumset", DescribeRole.Definition,
                "For a finite set F and natural numbers L and n, keep precisely the members of nF strictly below L."),
            Node("reflectedGapset", "Reflection after adjoining an interval", DescribeRole.Definition,
                "Adjoin the natural interval [L,D] to F and map each element x to D+1−x by natural subtraction."),
            Node("gapBoundary", "The boundary of the initial gap interval", DescribeRole.Definition,
                "The boundary is D+2−L, with natural subtraction."),
            Node("card_nsmul_reflectedGapset", "Exact sumset cardinality", DescribeRole.Theorem,
                "Suppose F contains 0, every member of F lies below L, D ≥ 2L−1 and n ≥ 1. The size of n times the reflected gapset equals the size of the truncated nF plus nD+1−L.",
                "Before reflection, sums using an interval point fill [L,nD], disjoint from the sums below L. Reflection sends the corresponding sums x to n(D+1)−x and preserves their count."),
            Node("reflectedSemigroup", "The additive submonoid of nongaps", DescribeRole.Definition,
                "When all members of F lie below L and D ≥ 2L−1, the carrier is the complement in the naturals of the reflected gapset. Zero belongs to it. Every positive nongap is at least D+2−L, so the sum of two positive nongaps exceeds D+1."),
            Node("reflectedGapset_eq_complement", "The gapset is the full complement", DescribeRole.Theorem,
                "If every fringe point is below L and D ≥ 2L−1, the reflected finite set is exactly the complement of the reflected additive submonoid."),
            Node("reflectedSemigroup_depth_two", "Least multiplicity and conductor", DescribeRole.Theorem,
                "Assume 0 belongs to F, every point of F lies below L, D ≥ 2L−1 and L−1 is absent from F. The least positive nongap is m=D+2−L. The least index from which every integer belongs to the submonoid is c=D+2. The natural quotient (c+m−1)/m equals two."),
            Node("beta_reflectedGapset_construction", "Exact signed excess at positive orders", DescribeRole.Theorem,
                "If 0 belongs to F and every point of F is below L, take any natural d ≥ 1 and set D=L+(L+d)−2. For every n ≥ 1 the signed excess of the reflected gapset equals the truncated nF cardinality minus (|F|−1) minus (d+2·(|F|−1))·(n−1). The subtraction in this identity is in the integers."))));

    private static DocumentBlock Node(string name, string title, DescribeRole role, params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(paragraphs.Select(paragraph => Paragraph(Text(paragraph))).ToArray()), role);

    private static Formula ExcessAt(Formula index) =>
        new Formula.Apply(new Formula.Subscript(F.Beta, Id("G")), [index]);

    private static Formula Excess()
    {
        var n = Id("n");
        var g = Id("G");
        return F.Disp(Equal(ExcessAt(n),
            Subtract(new Formula.Absolute(F.Seq(n, g)),
                Multiply(Subtract(Multiply(Num(2), n), Num(1)),
                    Subtract(new Formula.Absolute(g), Num(1))))));
    }

    private static Formula Support()
    {
        var n = Id("n");
        var atLeastTwo = new Formula.Relation(Num(2), FormulaRelationOperator.LessThanOrEqual, n);
        var positive = new Formula.Relation(Num(0), FormulaRelationOperator.LessThan, ExcessAt(n));
        var support = new Formula.Apply(F.Seq(F.Mathcal, F.Grp(F.Id("B"))), [Id("G")]);
        return F.Disp(Equal(support, F.Seq(F.OpenBrace, n, F.Sp, F.Mid, F.Sp,
            new Formula.Logic(atLeastTwo, FormulaLogicOperator.And, positive), F.CloseBrace)));
    }
}
