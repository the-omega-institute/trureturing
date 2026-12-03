using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Steiner;

internal sealed class LinWeightedStarSpansDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Estimation/lin2026randomsubtreelengths");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On a finite weighted star the subtree-span law and the first-pair and ordered-tail law determine one another.",
        H("Subtree-length laws of weighted stars"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-iso-profiles"), DeclarationHandle.Create(Prefix + "weightedIso_iff_sortProfile_eq"),
                H("Weighted stars and sorted profiles"), StatementSource.FromAuthor(Disp(WeightedisoIffSortprofileEqFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The center has degree at least two and all other vertices have degree one. A weight-preserving graph isomorphism fixes the center and matches leaf lengths. Conversely, a match of the sorted index profiles gives a permutation of the leaves and the corresponding weight-preserving isomorphism."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("span-edges"), DeclarationHandle.Create(Prefix + "spanEdges_eq_image"),
                H("Spokes of the minimal subtree"), StatementSource.FromAuthor(Disp(SpanedgesEqImageFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The span is the union of the edges on the unique simple paths between selected leaves. When at least two leaves are selected, every such path uses the spokes of its endpoints, and each selected leaf occurs in one of those pairs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("span-sequence"), DeclarationHandle.Create(Prefix + "spanSequence_eq_cumulative"),
                H("Cumulative subtree lengths"), StatementSource.FromAuthor(Disp(SpansequenceEqCumulativeFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For a palette of size m and n = r + 2 leaves, the first recorded length is the sum of the first two spokes. Each later spanning subtree adds precisely the spoke of the newly selected leaf."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("span-law-equivalence"), DeclarationHandle.Create(Prefix + "spanLaw_eq_iff"),
                H("Equality of span laws and pair-and-tail laws"), StatementSource.FromAuthor(Disp(SpanlawEqIffFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Cumulative summation maps the initial pair sum and ordered tail to the sequence of subtree lengths. Taking the initial coordinate and consecutive differences inverts this map. The point masses therefore give equivalent tests for equality of the full laws."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("span-law-injective"), DeclarationHandle.Create(Prefix + "spanLaw_injective"),
                H("Identifiability from the whole sequence"), StatementSource.FromAuthor(Disp(SpanlawInjectiveFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Strictly increasing palettes of at most 2n − 2 lengths give injectivity on signed masses, where n is the number of leaves. Lin's positive-edge model is included. The observation is the joint sequence from W₂ to Wₙ under a uniform ordering of the distinct leaves."))),
                DescribeRole.Theorem))));

    private static Formula SpanlawInjectiveFormula() =>
        WhenOrdered(Implies(Cutoff(), Call("Injective", Call("spanLaw", P))));

    private static Formula WeightedisoIffSortprofileEqFormula() =>
        Implies(Le(Num(2), Id("n")), Implies(Call("Injective", P),
        Iff(Call("WeightPreservingStarIsoExists", P, Id("c"), Id("d")),
            Equal(Call("sortProfile", Id("c")), Call("sortProfile", Id("d"))))));

    private static Formula SpanedgesEqImageFormula() =>
        Implies(Le(Num(2), Call("card", Id("S"))),
        Equal(Call("spanEdges", Id("S")), Call("image", Id("spoke"), Id("S"))));

    private static Formula SpansequenceEqCumulativeFormula() =>
        Equal(Call("spanSequence", P, Id("c"), Id("sigma")),
        Call("cumulative", Call("read", P, Id("c"), Id("sigma"))));

    private static Formula SpanlawEqIffFormula() =>
        Iff(Equal(Call("spanLaw", P, Id("mu")), Call("spanLaw", P, Id("nu"))),
        Equal(Call("law", P, Id("mu")), Call("law", P, Id("nu"))));

    private static Formula Id(string name) => DefinitionDsl.Id(name);

    private static Formula P => Id("palette");

    private static Formula Le(Formula a, Formula b) =>
            new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);

    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
            new Formula.Logic(a, op, b);

    private static Formula Implies(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Implies, b);

    private static Formula Iff(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Iff, b);

    private static Formula WhenOrdered(Formula body) => Implies(Call("StrictMono", P), body);

    private static Formula Cutoff() => Le(Id("m"), Subtract(Multiply(Num(2), Id("n")), Num(2)));
}
