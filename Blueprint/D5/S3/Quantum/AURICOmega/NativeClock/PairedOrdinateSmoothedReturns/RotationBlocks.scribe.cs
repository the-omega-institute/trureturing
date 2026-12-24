using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns;

internal sealed class RotationBlocksDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/RotationBlocks";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Zeros/omegainstitute2026pairedordinatereturns");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Physical returns of the reflection-paired prime clocks",
        H("Physical returns of the reflection-paired prime clocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("common-reflection-self-adjoint-part"),
                DeclarationHandle.Create(Owner + ".paired_channel_eq_self_adjoint_part"),
                H("Common reflection takes the self-adjoint part"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("In the orthonormal real operator basis, averaging over common reflection averages the forward channel and its transpose. The transpose is the Hilbert–Schmidt adjoint in these coordinates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-symmetric-traceless-blocks"),
                DeclarationHandle.Create(Owner + ".blocks_symmetric_traceless"),
                H("The three non-scalar blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The left, right, and joint rotation blocks are symmetric and each has trace zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-paired-return-formulas"),
                DeclarationHandle.Create(Owner + ".physical_paired_return_formulas"),
                H("Baselines and independent-step return differences"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The Bell and uniform twelve-ray one-step returns are one sixteenth and one quarter. Their increments after a second independent draw are the sum of the three squared Frobenius norms divided by sixteen and the squared joint-block norm divided by twelve, respectively."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("uniform-ray-detects-joint-block"),
                DeclarationHandle.Create(Owner + ".physical_real_detects_joint"),
                H("Detection by the uniform twelve-ray test"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The real-ray return increases strictly after an independent second draw exactly when the joint rotation block is nonzero."))),
                DescribeRole.Theorem))));
}
