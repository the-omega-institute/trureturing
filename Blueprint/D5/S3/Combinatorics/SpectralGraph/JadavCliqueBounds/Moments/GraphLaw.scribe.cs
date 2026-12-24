using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class GraphLawDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/GraphLaw",
            "Joint Bernoulli edge law and standardized edge moments.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.Real.Sqrt"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Probability.Independence.InfinitePi"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Probability.Independence.Integration")),
        H("Joint law of the edge indicators"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("present-joint-law"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/GraphLaw.present_joint_law"),
                H("Joint law of the edge indicators"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The pushforward of the actual binomial random graph law is the Bernoulli product over unordered vertex pairs. A diagonal coordinate is constantly false. Standardizing the off-diagonal coordinates gives the independent edge variables used by the two moment calculations."))),
                DescribeRole.Theorem))));
}
