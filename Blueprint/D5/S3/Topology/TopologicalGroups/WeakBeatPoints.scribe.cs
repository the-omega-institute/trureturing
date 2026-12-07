using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.TopologicalGroups;

internal sealed class WeakBeatPointsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/TopologicalGroups/WeakBeatPoints";
    private static readonly LibraryNoteRef BorsichChocano =
        LibraryNoteRef.Create("D5/L/Topology/borsichchocano2026alexandroff");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weak beat points exist exactly in nondiscrete T₀ Alexandroff paratopological groups.",
        H("Weak beat points of Alexandroff paratopological groups"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("down-weak-beat-point"),
                DeclarationHandle.Create(Module + ".DownWeakBeatPoint"),
                H("Down weak beat point"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(BorsichChocano),
                Blocks(Paragraph(Text(
                    "The minimal open neighborhood of a point, with that point removed, "
                    + "is contractible in its subspace topology."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("up-weak-beat-point"),
                DeclarationHandle.Create(Module + ".UpWeakBeatPoint"),
                H("Up weak beat point"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(BorsichChocano),
                Blocks(Paragraph(Text(
                    "The minimal closed neighborhood of a point, with that point removed, "
                    + "is contractible in its subspace topology."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weak-beat-point"),
                DeclarationHandle.Create(Module + ".WeakBeatPoint"),
                H("Weak beat point"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(BorsichChocano),
                Blocks(Paragraph(Text("A point is a down weak beat point or an up weak beat point."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weak-beat-point-classification"),
                DeclarationHandle.Create(Module + ".weakBeatPoint_classification"),
                H("Discreteness classifies weak beat points"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(BorsichChocano),
                Blocks(
                    Paragraph(Text(
                        "A T₀ Alexandroff group with continuous multiplication has a weak beat "
                        + "point if and only if its topology is nondiscrete. In that case every point "
                        + "has two contractible punctured minimal neighborhoods. This answers the "
                        + "noncompact question in Section 4.1 under the T₀ convention of Section 2 "
                        + "and also applies to compact groups.")),
                    Paragraph(Text(
                        "With the order oriented so that the minimal open neighborhoods are "
                        + "principal lower sets, fixed translations preserve the order on both "
                        + "sides. Nondiscreteness yields a strict comparison and hence an element "
                        + "a greater than the identity. On the strict positive cone, right "
                        + "multiplication by a is pointwise above both the identity map and the "
                        + "constant a. On the strict negative cone, right multiplication by the "
                        + "inverse of a is pointwise below both the identity map and that constant "
                        + "inverse.")),
                    Paragraph(Text(
                        "For continuous maps related pointwise by specialization, use the first "
                        + "map before time one and the second at time one in the real unit "
                        + "interval. The second preimage of each open set lies in the first, so "
                        + "the preimage under the homotopy is open. Concatenating the resulting "
                        + "homotopies contracts the cones. Left translation gives the corresponding "
                        + "contractions at each point. In the discrete case the punctured "
                        + "neighborhoods are empty, which excludes contractibility."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("borsich-chocano-2026-weak-beat-points"),
                    ResolutionKind.Proved)))));
}
