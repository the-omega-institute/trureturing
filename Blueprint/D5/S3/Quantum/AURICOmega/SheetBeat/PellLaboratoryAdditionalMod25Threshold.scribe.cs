using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellLaboratoryAdditionalMod25ThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Seven additional residue roots modulo 25 exclude exact threshold equality for nonempty words in the fixed Pell laboratory.",
        H("Seven additional modulo-25 obstructions to finite Pell threshold equality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("has-hit-at-additional-mod25-root"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryAdditionalMod25Threshold.has_hit_at_additional_mod25_root"),
                H("Claim of a Pell threshold hit with an additional residue root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The fixed seed is wwᵀ/10 with w = (2, 1, 1, −2)ᵀ. The claim uses the fixed laboratory Bell reader, frame-zero pinch, and a nonempty chronological word on the 64 native addresses with one shared retention c in [0, 1]. It asks for squared Bell score 196/25 and a primitive integer polynomial with irreducible rational image, a real root at (1 − c)/2, and a root at one of 2, 7, 9, 14, 17, 19, or 24 modulo 25."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("no-hit-at-additional-mod25-root"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryAdditionalMod25Threshold.no_hit_at_additional_mod25_root"),
                H("Exact finite threshold equality is excluded at the seven additional roots"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The shared native terminal argument turns a putative threshold hit into a vanishing integral comparison at a final side row. Primitive divisibility forces that comparison to vanish at the specified residue root.")),
                    Paragraph(Text("Two affine tables with 285 and 313 representatives track the block coordinates up to multiplication by units. The kernel checks each representative transition and the nonzero final side reads needed for the seven roots.")),
                    Paragraph(Text("The separate residue-12 theorem uses its own 221-representative certificate. The seven-point result concerns finite exact equality under the stated root condition. The global crossing remains open."))),
                DescribeRole.Theorem))));
}
