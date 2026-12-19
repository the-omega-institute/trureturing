using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ShankarWords;

internal sealed class ShankarQuestion94Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/ShankarWords/ShankarQuestion94.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/shankar2026canon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three compatible Dyck paths encode Shankar's lattice words and their cut-parameter fibers.",
        H("Shankar's Question 9.4"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("compatible-dyck-triples"), DeclarationHandle.Create(Owner + "PathTriple"),
                H("Compatible triples of Dyck paths"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take paths A, B and C of the same semilength k. For every index i from 1 to k, "
                    + "let gᵢ be the number of east steps before north step i of A and hᵢ the number "
                    + "of north steps before east step i of B. Require the vertex (gᵢ,hᵢ) in C "
                    + "and require gᵢ = k or hᵢ = 0."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("dyck-triple-equivalence"), DeclarationHandle.Create(Owner + "tripleDyckEquiv"),
                H("Projection and insertion are inverse"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Project a lattice word onto the pairs 12, 23 and 13, with the smaller letter "
                    + "stepping east and the larger north. The prefix inequalities make these Dyck "
                    + "paths in the region y ≤ x. A 321 with middle letter 2ᵢ exists precisely when "
                    + "hᵢ > 0 and gᵢ < k. Conversely, insert each 2ᵢ at its vertex of C. Both "
                    + "coordinates are nondecreasing in i, and coincident sites receive their "
                    + "twos in order. The insertion proof recovers all three projections and "
                    + "the lattice and avoidance conditions. This gives an equivalence for every k, "
                    + "including the empty word and empty triple when k = 0."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("shankar-question-9-4"), DeclarationHandle.Create(Owner + "result"),
                H("Projection and insertion are inverse on each cut-parameter fiber"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "In A, b is the number of north steps strictly before its final east step. "
                        + "In C, c is the ordinate of the start of its final east step. If b is positive, "
                        + "r is the abscissa of the start of north step b in A. If b = 0, r is absent.")),
                    Paragraph(Text(
                        "For any split w = p · 1 · q with no 1 in q, the two counts are the "
                        + "numbers of twos and threes in p. If p contains no 2, the readout "
                        + "for r is absent. For every split p = u · 2 · v with no 2 in v, "
                        + "r is the number of ones in u. These are the literal parameters of "
                        + "Theorem 7.1 and establish the fixed-path alternative of Question 9.4.")),
                    Paragraph(Text(
                        "For every k and every choice of b, c and optional r, projection and "
                        + "insertion restrict to an equivalence between the words and compatible "
                        + "triples with those readouts. After forgetting the readout constraints, "
                        + "both maps are the original projection and insertion. The equivalence "
                        + "includes empty fibers and the triple of empty paths at k = 0."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("shankar-2026-question-9-4"),
                    ResolutionKind.Proved))),
        anchors: [Anchor.ParseCanonical("lit/shankar2026canon")]));
}
