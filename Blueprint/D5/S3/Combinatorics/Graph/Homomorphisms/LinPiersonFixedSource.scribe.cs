using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Homomorphisms;

internal sealed class LinPiersonFixedSourceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fix the source graph and vary the target in the H-chromatic labeling sum, allowing loops in both graphs.",
        H("Fixed-source H-chromatic spanning"),
        Blocks(
            DescribeDeclaration("looped-graph", "LoopedGraph", "Undirected graph with possible loops",
                "A symmetric adjacency relation records each adjacent pair, including diagonal pairs.",
                DescribeRole.Definition),
            DescribeDeclaration("labeling-sum", "hChromatic", "H-chromatic labeling sum",
                "Each adjacency-preserving map contributes the product of the variables assigned to its vertex images, summed over all bijective target labelings.",
                DescribeRole.Definition),
            DescribeDeclaration("spanning-family", "HasSpanningFamily", "Fixed-source spanning family",
                "Use one target of the same order as the source for each partition. The labeling sums must span the homogeneous symmetric polynomials of that degree.",
                DescribeRole.Definition),
            DescribeDeclaration("homogeneous-symmetric", "hChromatic_mem_symmetricDegree",
                "Homogeneity and symmetry of the labeling sum",
                "Each monomial uses one variable per source vertex. Renaming variables permutes the target labelings."),
            DescribeDeclaration("isolate-factor", "hChromatic_of_isolated",
                "An isolated source vertex supplies a power-sum factor",
                "Its image can be chosen independently of the restricted homomorphism. The sum over its image gives the first power sum for every labeling."),
            DescribeDeclaration("isolate-obstruction", "not_hasSpanningFamily_of_isolated",
                "An isolated source vertex obstructs spanning",
                "Evaluation at the variables 1, 1, -2 and zeros annihilates every such labeling sum. The power sum of degree at least three evaluates to a nonzero value."),
            DescribeDeclaration("exact-coefficient", "coeff_hChromatic_eq_scale_mul_fiberRow",
                "Exact ordinary monomial coefficient",
                "Permuting the unused labels and the labels of each equal positive exponent gives the factorial scaling of the homomorphism count."),
            DescribeDeclaration("partition-coordinates", "partitionCoordinateEquiv",
                "Partition coordinates for the symmetric subspace",
                "Exponents of degree n are in the same permutation orbit precisely when their positive parts agree as a multiset. A coefficient on one representative determines all coefficients in its orbit.",
                DescribeRole.Definition),
            DescribeDeclaration("fiber-count-spanning", "hasSpanningFamily_iff_fiberRow",
                "Spanning in fiber counts",
                "The coefficients of the labeling sum are obtained by applying an invertible diagonal scaling to the fiber counts.")),
        []));

    private static Formula N => F.Id("n");
    private static Formula G => F.Id("G");
    private static Formula HGraph => F.Id("H");
    private static Formula Vertex => F.Id("v");
    private static Formula Partition => F.Id("p");
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Equal(Formula a, Formula b) => Seq(a, Sp, Eq, Sp, b);
    private static Formula Imp(Formula a, Formula b) => Seq(a, Sp, Longrightarrow, Sp, b);
    private static Formula LabelingSum(Formula g, Formula h) => Call("hChromatic", g, h);
    private static Formula Span(Formula rows) => Call("span", Call("range", rows));
    private static Formula Degree => Call("symmetricDegree", N);
    private static Formula Family => Call("HasSpanningFamily", G);
    private static Formula Isolate => Call("IsIsolated", G, Vertex);
    private static Formula ForTargets(Formula body) =>
        Seq(Exists, Sp, HGraph, Sp, Colon, Sp, Call("Partition", N), Sp, To, Sp,
            Call("LoopedGraph", Call("Fin", N)), Comma, Sp, body);
    private static Formula Statement(string name) => name switch
    {
        "LoopedGraph" => Seq(Call("LoopedGraph", F.Id("V")), Sp, Colon, Sp, Call("Type")),
        "hChromatic" => Seq(LabelingSum(G, HGraph), Sp, Colon, Sp,
            Call("MvPolynomial", Call("Fin", N), Seq(Mathbb, Grp(F.Id("Q"))))),
        "HasSpanningFamily" => Seq(Family, Sp, Iff, Sp,
            ForTargets(Equal(Span(Seq(Partition, Sp, Mapsto, Sp,
                LabelingSum(G, Call("H", Partition)))), Degree))),
        "hChromatic_mem_symmetricDegree" => Seq(LabelingSum(G, HGraph), Sp, InMacro, Sp, Degree),
        "hChromatic_of_isolated" => Imp(Isolate, Equal(LabelingSum(G, HGraph),
            Seq(new Formula.Subscript(F.Id("p"), D(1)), Sp, LabelingSum(Call("delete", G, Vertex), HGraph)))),
        "not_hasSpanningFamily_of_isolated" =>
            Imp(Seq(D(3), Sp, Le, Sp, N, Sp, Land, Sp, Isolate), Seq(Neg, Sp, Family)),
        "coeff_hChromatic_eq_scale_mul_fiberRow" =>
            Equal(Call("coeff", LabelingSum(G, HGraph), Call("representativeExponent", N, Partition)),
                Seq(Call("monomialScale", N, Partition), Sp, Call("fiberRow", G, HGraph, Partition))),
        "partitionCoordinateEquiv" =>
            Call("LinearEquiv", Degree, Seq(Call("Partition", N), Sp, To, Sp, Seq(Mathbb, Grp(F.Id("Q"))))),
        _ => Seq(Family, Sp, Iff, Sp,
            ForTargets(Equal(Span(Seq(Partition, Sp, Mapsto, Sp,
                Call("fiberRow", G, Call("H", Partition)))), Call("univ", Seq(Call("Partition", N), Sp, To, Sp, Seq(Mathbb, Grp(F.Id("Q"))))))))
    };

    private static DocumentBlock DescribeDeclaration(string id, string name, string title, string prose,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(Disp(Statement(name))),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/linpierson2025distinguishability")),
            Blocks(Paragraph(Text(prose))), role);
}
