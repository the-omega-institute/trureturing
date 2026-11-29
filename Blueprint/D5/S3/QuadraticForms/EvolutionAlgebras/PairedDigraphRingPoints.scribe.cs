using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class PairedDigraphRingPointsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphRingPoints";
    private const string Digest =
        "The full automorphism functor of the paired digraph product over commutative rings.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static Formula Apply(Formula function, params Formula[] args) =>
        new Formula.Apply(function, [.. args]);
    private static Formula Op(string name, params Formula[] args) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), args);
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Presentation(string declaration)
    {
        var a = F.Id("A");
        var x = F.Id("x");
        var i = F.Id("i");
        var q = F.Id("q");
        var r = F.Id("r");
        var z = F.Id("z");
        var w = F.Id("w");
        var sigma = F.Id("s");
        var parameters = Op("Parameters", a);
        var points = Op("Aut", a);
        var action = Op("act", z, q, x);
        var point = Op("point", sigma);
        var inverseRow = Op("row", sigma, i);
        var summand = Multiply(Sub(q, sigma), Apply(x, inverseRow));
        return declaration switch
        {
            "automorphismMulEquiv" => Seq(parameters, Sp, Sim, Sp, points),
            "actionAut_apply" => Equal(Apply(action, i),
                Multiply(z, Seq(Sub(Sum, sigma), Sp, Grp(summand)))),
            "parameter_mul" => Equal(Multiply(Op("pair", z, q), Op("pair", w, r)),
                Op("pair", Multiply(z, w), Op("convolution", q, r))),
            "fieldSpecialization" => Equal(
                Op("transport", Op("act", z, point)), Op("fieldAction", z, sigma)),
            _ => throw new System.ArgumentOutOfRangeException(nameof(declaration))
        };
    }

    private static DocumentBlock DescribeResult(string id, string declaration, string title, string text,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.FromAuthor(Disp(Presentation(declaration))), AssessedProvenance.FromRepo(Survey),
            Blocks(Paragraph(Text(text))), role);

    public DocumentDefinition Create() =>
        DocumentDefinition.Create(ScribeNode.Create(Digest, H("The paired digraph automorphism functor"),
            Blocks(
                Paragraph(Text(
                    "Let Γ be a finite nonempty strongly connected loopless directed graph and let m ≥ 2. "
                    + "Over a commutative ring K, the basis has two copies eᵥ and fᵥ of each vertex. "
                    + "The mixed products vanish and the constant tuples give eᵥ + fᵥ + ∑ᵥ→𝑤 e𝑤 "
                    + "and eᵥ, respectively. The explicit block inverse makes these products "
                    + "a basis over every K.")),
                DescribeResult("pointwise-isomorphism", "automorphismMulEquiv",
                    "The full group at each ring",
                    "The parameters consist of a single unit ζ with ζ^(m−1) = 1 and a complete orthogonal "
                    + "idempotent partition q indexed by Aut(Γ). On each nonzero permutation corner, loops "
                    + "recognize the first copy, matching edges recover the second, and directed paths make all "
                    + "row units equal. The resulting corner scalars sum to ζ. This uses the original ring and "
                    + "includes disconnected and nonreduced rings. The zero ring gives a singleton on both sides.",
                    DescribeRole.Definition),
                DescribeResult("action", "actionAut_apply", "The linear action in coordinates",
                    "At row i the map has value ζ times the sum, over graph automorphisms σ, "
                    + "of qσ times the input coordinate at the inverse paired permutation of i."),
                DescribeResult("convolution", "parameter_mul", "Multiplication of the parameters",
                    "Multiply the scalar roots and convolve the partitions. The coefficient at υ is the sum "
                    + "of qσ rτ over στ = υ, in the order of composition of the linear maps."),
                DescribeResult("field-specialization", "fieldSpecialization", "Exact field specialization",
                    "The ring construction specializes to the original multilinear product. In the field "
                    + "classification, the graph permutation corresponds to the partition concentrated at "
                    + "that permutation. Under this identification the earlier field map and the ring map "
                    + "give the same linear equivalence.",
                    DescribeRole.Definition))));
}
