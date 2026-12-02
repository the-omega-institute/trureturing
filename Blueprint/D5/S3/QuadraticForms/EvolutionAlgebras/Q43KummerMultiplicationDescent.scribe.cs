using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class Q43KummerMultiplicationDescentDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/QuadraticForms/EvolutionAlgebras/Q43KummerMultiplicationDescent.";
    private const string Digest =
        "Equivariant affine Kummer multiplication descends to a normalized unit cocycle.";
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    private static DocumentBlock Statement(string declaration, string title, string text,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Survey),
            Blocks(Paragraph(Text(text))),
            role);

    public DocumentDefinition Create() => DocumentDefinition.Create(
        ScribeNode.Create(
            Digest,
            H("Multiplication in Kummer fibres"),
            Blocks(
                Paragraph(Text(
                    "Let K be a nonzero commutative ring, Q a group and n = m − 1 > 0. "
                    + "Choose units s(q) in K with s(1) = 1. In the chosen Kummer coordinates "
                    + "the fibre algebra A(q) is K[X]/(Xⁿ − s(q)). The multiplication maps "
                    + "A(qr) to A(q) tensor_K A(r). On coefficient algebras in the universe "
                    + "of K, its induced operation on points is associative and scales by ab "
                    + "when the first and second coordinates are scaled by a and b with "
                    + "aⁿ = bⁿ = 1. The identity section has coordinate 1.")),
                Paragraph(Text(
                    "In the tensor square of A(q) tensor_K A(r), the two images of each "
                    + "universal root differ by a unit with nth power one. Independent "
                    + "equivariance makes the two images of the product coordinate divided "
                    + "by the input coordinates equal. Applying the tensor of the two constant "
                    + "coefficient maps to one factor recovers the scalar c(q,r). The power "
                    + "equation and the multiplication laws are tested on universal points "
                    + "in the pair, single and triple fibre algebras.")),
                Paragraph(Text(
                    "For a central extension presented in equivariant fibre coordinates, "
                    + "multiplying by a kernel point in either input multiplies the product "
                    + "by the same kernel point. Applying both actions gives the stated "
                    + "equivariance. The descent starts with these fibre coordinates and "
                    + "multiplication maps.")),
                Statement("fibreEquiv", "Points of a Kummer fibre",
                    "For m > 1, evaluation at the root identifies K-algebra maps A(q) → S "
                    + "with the units z in S satisfying zⁿ = s(q) in S. The inverse is the "
                    + "unique algebra homomorphism with this root value. Postcomposition "
                    + "maps these units along the coefficient algebra homomorphism.",
                    DescribeRole.Definition),
                Statement("descend", "The descended normalized Kummer data",
                    "For the normalized associative and independently equivariant affine "
                    + "multiplication, the recovered scalars are units. Their nth powers are "
                    + "s(qr)/(s(q)s(r)), c(1,q) = c(q,1) = 1, and "
                    + "c(q,r)c(qr,t) = c(r,t)c(q,rt).", DescribeRole.Definition),
                Statement("fibre_mul", "Evaluation preserves multiplication",
                    "For every commutative K-algebra S and every pair of fibre maps to S, "
                    + "evaluating their product via the affine multiplication gives "
                    + "the Kummer fibre point with coefficient zy c(q,r) in S. "
                    + "The coefficient algebras include nonreduced rings and the zero ring. "
                    + "The argument includes n = 1 and exponents divisible by the characteristic."))));
}
