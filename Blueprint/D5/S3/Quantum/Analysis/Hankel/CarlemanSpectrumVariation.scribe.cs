using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CarlemanSpectrumVariationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CarlemanSpectrumVariation";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026uniformwidth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Variation of the squared Carleman multiplier",
        H("Variation of the squared Carleman multiplier"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("carleman-spectrum-variation"),
                DeclarationHandle.Create(Owner + ".carlemanSpectrum_variation_le"),
                H("The squared Carleman multiplier has total variation at most one half"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The multiplier is even. It increases to a maximum of one "
                    + "quarter on the negative half-line and decreases on the positive half-line. "
                    + "Each half-line contributes at most one quarter to the variation. "
                    + "Restriction to a set of frequencies cannot increase this bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("carleman-spectrum-exact-variation"),
                DeclarationHandle.Create(Owner + ".carlemanSpectrum_variation_eq_abs_deriv_integral"),
                H("The whole-line variation equals the absolute derivative integral and is one half"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The multiplier tends to zero at infinity. Intervals with "
                    + "endpoints at zero and at opposite frequencies recover the full variation in "
                    + "the limit. On each half-line the absolute derivative integrates to one quarter "
                    + "by the fundamental theorem of calculus and evenness."))),
                DescribeRole.Theorem))));
}
