using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class KramersTripleDependencyObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three distinct rooted dependencies are obstructed in the two literal quaternionic normalizer branches.",
        H("Kramers three-dependency normalizer obstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("no-pure-imaginary-normalizer"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersTripleDependencyObstruction.no_pure_imaginary_normalizer"),
                H("No pure-imaginary normalizer transverse configuration"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The actual three complex transverse overlaps have the stipulated quaternionic-MU-forced values and their literal norms. "
                    + "The overlap cocycle and norms give five polynomial equalities. "
                    + "An explicit integer polynomial combination is the nonzero constant 112404, proving contradiction with ordinary exact arithmetic."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-three-aligned-complex-circle"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersTripleDependencyObstruction.no_three_aligned_complex_circle"),
                H("No three aligned dependencies in the complex-circle normalizer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The literal transverse overlap identities and two physical mixed-slot energy tests on each actual external edge determine two polynomial constraints in the axial coordinates and the rational half-angle phase. "
                    + "Cyclic elimination and positivity force the phase to be cubic. "
                    + "The nonzero transverse masses then force all three actual transverse vectors to agree, contradicting the required conjugated phase transport on the remaining edge. "
                    + "The complete physical reduction from common Kramers bases to these normalizer coordinates remains separately written; this endpoint is the exact conditional coordinate obstruction, not unrestricted MUB nonexistence."))),
                DescribeRole.Theorem))));
}
