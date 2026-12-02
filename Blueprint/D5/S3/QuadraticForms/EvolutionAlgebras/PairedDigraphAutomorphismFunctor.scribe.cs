using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class PairedDigraphAutomorphismFunctorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor";
    private const string Digest =
        "Base change and the product coordinate algebra for paired digraph automorphisms.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static Formula Apply(Formula function, params Formula[] args) =>
        new Formula.Apply(function, [.. args]);
    private static Formula Op(string name, params Formula[] args) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula CoordinatePoints(Formula r, Formula m, Formula k, Formula s) =>
        Op("AlgHom", k, Op("CoordinateRing", r, k, m), s);
    private static Formula CoordinateContext(Formula body) =>
        All("R", F.Id("FiniteStronglyConnectedLooplessDigraph"),
            All("m", F.Id("ArityAtLeastTwo"), All("K", F.Id("CommutativeRing"),
                All("S", Op("CommutativeAlgebra", F.Id("K")), body))));
    private static Formula Presentation(string declaration)
    {
        var b = F.Id("B");
        var f = F.Id("f");
        var g = F.Id("g");
        var q = F.Id("q");
        var z = F.Id("z");
        var m = F.Id("m");
        var r = F.Id("R");
        var k = F.Id("K");
        var s = F.Id("S");
        var t = F.Id("T");
        var points = CoordinatePoints(r, m, k, s);
        return declaration switch
        {
            "baseChange_matrix" => Equal(Op("matrix", Op("baseChange", g, f)),
                Op("mapEntries", g, Op("matrix", f))),
            "mapParametersHom_apply" => Equal(Op("mapParameters", g, Op("pair", z, q)),
                Op("pair", Apply(g, z), Seq(g, Sp, Circ, Sp, q))),
            "graphPointsIso" => Seq(F.Id("Parameters"), Sp, Sim, Sp, F.Id("Aut")),
            "coordinatePointEquiv" => CoordinateContext(
                Seq(points, Sp, Sim, Sp, Op("Aut", r, s, m))),
            "coordinatePointEquiv_natural" => CoordinateContext(
                All("T", Op("CommutativeAlgebra", k), All("g", Op("AlgHom", k, s, t),
                    All("f", points, Equal(Op("eval", r, m, t, Seq(g, Sp, Circ, Sp, f)),
                        Op("baseChange", g, Op("eval", r, m, s, f))))))),
            "coordinatePointEquiv_mul" => CoordinateContext(
                All("f", points, All("g", points,
                    Equal(Op("eval", r, m, s, Op("coordinateConvolution", f, g)),
                        Seq(Op("eval", r, m, s, f), Sp, Cdot, Sp, Op("eval", r, m, s, g)))))),
            "coordinatePointsIso" => All("R", F.Id("FiniteStronglyConnectedLooplessDigraph"),
                All("m", F.Id("ArityAtLeastTwo"), All("B", F.Id("CommutativeRing"),
                    Seq(Op("RingHom", Op("IntegralCoordinateRing", r, m), b),
                        Sp, Sim, Sp, Op("Aut", r, b, m))))),
            _ => throw new System.ArgumentOutOfRangeException(nameof(declaration))
        };
    }

    private static DocumentBlock DescribeResult(string id, string declaration, string title, string text,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.FromAuthor(Disp(Presentation(declaration))), AssessedProvenance.FromRepo(Survey),
            Blocks(Paragraph(Text(text))), role);

    public DocumentDefinition Create() =>
        DocumentDefinition.Create(ScribeNode.Create(Digest, H("Base change and the coordinate ring"),
            Blocks(
                Paragraph(Text(
                    "For a finite nonempty strongly connected loopless digraph Γ and arity m ≥ 2, "
                    + "the orthogonal idempotent decomposition classifies the paired-product automorphisms "
                    + "over an arbitrary commutative coefficient ring.")),
                DescribeResult("base-change", "baseChange_matrix", "Base change on the automorphism matrices",
                    "A ring homomorphism sends the matrix of each actual linear equivalence to its "
                    + "entrywise image."),
                DescribeResult("parameter-map", "mapParametersHom_apply", "Base change on the parameters",
                    "A ring homomorphism applies to the scalar root and to each idempotent in the partition."),
                DescribeResult("natural-isomorphism", "graphPointsIso", "Naturality over all commutative rings",
                    "The group-valued functors use the same identity and composition laws as the corresponding "
                    + "ring homomorphisms. The natural isomorphism sends parameters to the actual product-preserving "
                    + "linear equivalence, with the displayed action and convolution.",
                    DescribeRole.Definition),
                DescribeResult("coordinate-representation", "coordinatePointEquiv",
                    "The product coordinate algebra",
                    "For every commutative base ring K and commutative K-algebra S, the representing algebra "
                    + "is K[z]/(z^(m−1)−1) tensored over K with the algebra of K-valued functions on "
                    + "the graph automorphism group. A point evaluates z to a scalar root and the characteristic "
                    + "functions of graph automorphisms to a complete orthogonal idempotent family. The forward "
                    + "map uses the resulting scalar and partition to construct the paired-product automorphism. "
                    + "The inverse recovers the scalar and partition from an automorphism and lifts their "
                    + "evaluations to the tensor product.",
                    DescribeRole.Definition),
                DescribeResult("coordinate-naturality", "coordinatePointEquiv_natural",
                    "Naturality of coordinate evaluation",
                    "Postcomposition by a K-algebra homomorphism agrees with entrywise base change "
                    + "of the associated automorphism matrix."),
                DescribeResult("coordinate-convolution", "coordinatePointEquiv_mul",
                    "Multiplication of coordinate points",
                    "The scalar-root comultiplication takes z to z ⊗ z. The characteristic function at υ "
                    + "maps to the sum of the tensors of characteristic functions at σ and τ over στ = υ. "
                    + "Convolution on the tensor product restricts to these two laws and corresponds to "
                    + "composition of the actual paired-product automorphisms."),
                DescribeResult("integral-representation", "coordinatePointsIso",
                    "Representation on commutative rings",
                    "Over the integers, ring homomorphisms from the same product coordinate algebra "
                    + "give the point functor on all commutative rings, including the zero ring, "
                    + "disconnected rings and nonreduced rings.",
                    DescribeRole.Definition),
                Paragraph(Text(
                    "The survey by Kaygorodov, Martín González and Viruel gives the paired construction, "
                    + "absolute simplicity and finite-group realization in binary arity in Theorem 10. "
                    + "Elduque and Labra give the binary diagonal-group calculation in Theorem 2.7 "
                    + "and the group-scheme exact sequence in Theorem 3.2.")),
                Paragraph(Text(
                    "By Frucht's connected simple graph realization theorem, replacing each undirected "
                    + "edge by two arrows realizes any finite group H as the graph factor. For every field K "
                    + "the full schemes in this family are the products μ_(m−1) × H_K, with H_K constant. "
                    + "For fixed m and K, a finite constant scheme G_K occurs exactly when K contains "
                    + "a primitive (m−1)st root and G is isomorphic to C_(m−1) × H for some finite H. "
                    + "For field-valued groups the corresponding direct factor has order |μ_(m−1)(K)|. "
                    + "The conclusion over all finite groups uses Frucht's published theorem. The Lean "
                    + "classification and representation apply to each graph satisfying the stated hypotheses.")))));
}
