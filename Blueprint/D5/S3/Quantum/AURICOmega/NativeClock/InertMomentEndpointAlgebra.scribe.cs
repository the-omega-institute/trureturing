using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class InertMomentEndpointAlgebraDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/InertMomentEndpointAlgebra";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativecircle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Chebyshev antiderivatives at the quadratic endpoints.",
        H("Chebyshev antiderivatives at the quadratic endpoints"),
        Blocks(
            Describe.Lean(DescribeId.Create("circle-shifted-primitive-derivative"),
                DeclarationHandle.Create(Owner + ".shiftedPrimitive_derivative"),
                H("Derivative of the shifted primitive"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "For odd primes at least seven, the derivative of the shifted primitive is the product of the quadratic endpoint factor and the second-kind Chebyshev polynomial at the obstruction index. This identity identifies the primitive used to compute the target mean."))), DescribeRole.Theorem))));
}
