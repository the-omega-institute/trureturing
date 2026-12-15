using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.QuantumDepth;

internal sealed class ReplacementDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/QuantumDepth/Replacement";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026quantumdepthquery");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Redraw and replacement of the signal registers.", H("Redraw and replacement of the signal registers"), Blocks(
            Describe.Lean(DescribeId.Create("quantum-depth-redraw-output"),
                DeclarationHandle.Create(Owner + ".redraw_output"),
                H("Independent redraw gives the common output"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Both signals become maximally mixed and the joint reference marginal is preserved."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quantum-depth-replace-first-eq-redraw"),
                DeclarationHandle.Create(Owner + ".replace_first_eq_redraw"),
                H("Replacing the first signal gives the redraw output"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Partial trace removes the first gate. The average action on the surviving signal depolarizes it at every positive depth."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quantum-depth-common-output-swap"),
                DeclarationHandle.Create(Owner + ".common_output_swap"),
                H("The common output is invariant under swapping signals"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Exchanging the registers gives the corresponding statement for replacing the second signal."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quantum-depth-common-output-replace-again"),
                DeclarationHandle.Create(Owner + ".common_output_replace_again"),
                H("The common output absorbs a second replacement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The second replacement leaves the common output fixed."))),
                DescribeRole.Theorem))));
}
