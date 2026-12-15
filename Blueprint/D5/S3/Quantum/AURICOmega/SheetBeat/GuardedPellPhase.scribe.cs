using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class GuardedPellPhaseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A guarded identity cut preserves the order of the native Pell row fold.",
        H("Guarded Pell folds and phase"),
        Blocks(Describe.Lean(
            DescribeId.Create("guarded-projective-fold"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/GuardedPellPhase.guarded_projectiveFold_eq"),
            H("Projective fold through a guard"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Let the prefix have identity rational gate product and identity frame permutation. The physical fold first reaches the actual prefix block, then executes the literal guard rows and the chronological suffix rows. All rows share one retention. The remaining conjugation is the suffix gate product and the scale uses the full word length."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("log-phase-ratio-fold-snoc"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/GuardedPellPhase.log_phaseRatio_foldl_snoc"),
            H("Logarithmic phase at every row cut"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Start at the fixed Pell block and use a common retention in the interval (0,1]. Appending one row adds the logarithm of the exact row multiplier to the log of the phase ratio. The invariant block inequalities supply the domain conditions at every finite cut."))),
            DescribeRole.Theorem))));
    }
}
