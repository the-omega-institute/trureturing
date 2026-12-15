using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellLaboratoryMod5ThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A root at three modulo five excludes exact threshold equality for every nonempty word in the fixed Pell laboratory.",
        H("A modulo-five obstruction to finite Pell threshold equality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("has-hit-at-mod5-root"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryMod5Threshold.has_hit_at_mod5_root"),
                H("Claim of an exact Pell threshold hit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The fixed seed is wwᵀ/10 with w = (2, 1, 1, −2)ᵀ. The claim uses the fixed laboratory Bell reader and a nonempty chronological word on the 64 native addresses with one shared retention c in [0, 1]. It asks for squared score 196/25 and a primitive integer polynomial with irreducible rational image, a real root at (1 − c)/2, and a root at 3 modulo 5."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("no-hit-at-mod5-root"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryMod5Threshold.no_hit_at_mod5_root"),
                H("The finite threshold hit is excluded"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The shared native terminal argument turns a putative threshold hit into a vanishing integral comparison at a final side row. Divisibility by the primitive relation forces zero at 3 modulo 5.")),
                    Paragraph(Text("The kernel checks 15 transitions on five raw states and the ten possible final side reads. Induction on the chronological prefix keeps the state in this table, where each side read is either 2 or 3 modulo 5.")),
                    Paragraph(Text("This covers any relation with the stated root modulo 5, including roots without lifts modulo 25. The empty word ties at every retention. Equality outside this arithmetic condition and attainment or overshoot at the global crossing remain open under this certificate."))),
                DescribeRole.Theorem))));
}
