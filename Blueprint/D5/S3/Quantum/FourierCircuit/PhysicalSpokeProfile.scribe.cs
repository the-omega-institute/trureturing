using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class PhysicalSpokeProfileDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical common-C3 spoke profiles",
        H("Physical common-C3 spoke profiles"), Blocks(
            Describe.Lean(DescribeId.Create("physical-common-c3-spoke-row"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/PhysicalSpokeProfile.original_row_iff"),
                H("An original relative determinant-one matrix row uses one shared phase and character difference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the original conjugate-transpose product of two spoke sector matrices. After detaching the distinct harmless prefactors, both upper entries have the same remaining vertex phase ratio and character ratio. The reduction preserves both cyclic flatness equations and each sector's squared profile. No equality of the two spoke profiles is assumed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-common-c3-balanced-triangle"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/PhysicalSpokeProfile.physical_balanced_triangle_exclusion"),
                H("A balanced triangle cannot occur in the common sector-determinant gauge"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start with the actual two normalized sector matrices relative to an anchor and the original product for the third transition. If all its sector readouts and both spoke profiles are balanced, the four rescaled spoke arrays have nontrivial cubic product classes. Balanced physical overlap forces the two reduced row products to have one common coefficient pattern, making the two required classes incompatible. This excludes the balanced triangle, not arbitrary common-C3 frames or MUB6."))),
                DescribeRole.Theorem))));
}
