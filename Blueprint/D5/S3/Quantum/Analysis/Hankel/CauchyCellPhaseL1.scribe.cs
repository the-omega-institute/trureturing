using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellPhaseL1Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellPhaseL1";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cauchy phase averaging on integrable trace-class fields", H("Cauchy phase averaging on integrable trace-class fields"), Blocks(
            Describe.Lean(DescribeId.Create("l1-phase-average-formula"),
                DeclarationHandle.Create(Owner + ".phaseAverageL1_apply_ae"),
                H("The Bochner formula on every representative"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease")),
                Blocks(Paragraph(Text("Circle translations preserve Haar measure. Bochner Fubini carries equality of input representatives to equality of the averaged classes. The positive exponential law gives the density in the book’s integral."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("l1-phase-average-contraction"),
                DeclarationHandle.Create(Owner + ".phaseAverageL1_contraction"),
                H("Contraction for an exponential frequency law"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease")),
                Blocks(Paragraph(Text("Loning’s exponential-law operator contracts the trace norm after integration over the phase. Unitary conjugation preserves the trace norm, circular translation preserves Haar measure, and the exponential density has total mass one."))),
                DescribeRole.Theorem))));
}
