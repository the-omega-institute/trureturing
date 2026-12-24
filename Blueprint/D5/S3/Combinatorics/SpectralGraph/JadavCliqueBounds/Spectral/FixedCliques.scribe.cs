using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral;

internal sealed class FixedCliquesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/FixedCliques",
            "Independent vertex blocks give arbitrarily large fixed cliques asymptotically.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Analysis.SpecificLimits.Basic"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Combinatorics.SimpleGraph.Clique"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Logic.Equiv.Fin.Basic"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.Probability.Independence.Basic")),
        H("Every fixed positive clique size occurs with probability tending to one"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("clique-num-failure-tendsto-zero"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/FixedCliques.cliqueNum_failure_tendsto_zero"),
                H("Every fixed positive clique size occurs with probability tending to one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use disjoint labeled vertex blocks of the given size. Their edge sets are disjoint, their clique events are independent, and the probability that all blocks fail tends to zero for positive p."))),
                DescribeRole.Theorem))));
}
