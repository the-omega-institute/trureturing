using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class PairedDigraphAutomorphismFunctorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor";
    private const string Digest =
        "Entrywise base change and an integral coordinate ring for paired digraph automorphisms.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static Formula Apply(Formula function, params Formula[] args) =>
        new Formula.Apply(function, [.. args]);
    private static Formula Op(string name, params Formula[] args) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), args);
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Presentation(string declaration)
    {
        var b = F.Id("B");
        var f = F.Id("f");
        var g = F.Id("g");
        var q = F.Id("q");
        var z = F.Id("z");
        var m = F.Id("m");
        return declaration switch
        {
            "baseChange_matrix" => Equal(Op("matrix", Op("baseChange", g, f)),
                Op("mapEntries", g, Op("matrix", f))),
            "mapParametersHom_apply" => Equal(Op("mapParameters", g, Op("pair", z, q)),
                Op("pair", Apply(g, z), Seq(g, Sp, Circ, Sp, q))),
            "graphPointsIso" => Seq(F.Id("Parameters"), Sp, Sim, Sp, F.Id("Aut")),
            "coordinatePointsIso" => Seq(Op("Hom", Op("CoordinateRing", m), b),
                Sp, Sim, Sp, Op("Aut", b)),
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
                DescribeResult("coordinate-representation", "coordinatePointsIso",
                    "The representing coordinate ring",
                    "Over the integers take one variable z and one variable qσ for each graph automorphism. "
                    + "Impose z^(m−1) = 1, ∑σ qσ = 1 and qσqτ = 0 for distinct σ and τ. Multiplying the sum "
                    + "relation by qσ proves each qσ is idempotent. Positivity of m−1 gives an inverse for z. "
                    + "Evaluating on these variables gives all maps out of this quotient and naturality "
                    + "identifies these maps with the underlying points of the automorphism functor.",
                    DescribeRole.Definition))));
}
