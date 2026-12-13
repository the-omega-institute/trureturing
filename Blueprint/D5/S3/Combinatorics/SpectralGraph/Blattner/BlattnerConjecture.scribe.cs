using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Blattner;

internal sealed class BlattnerConjectureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For all dyadic-minus-one path sizes at level at least four, the quadratic sign words have the conjectured count and cubic degree and its zero multiplicity are excluded.",
        H("Blattner Conjecture 5.3"),
        Blocks(
            Describe.Lean(DescribeId.Create("blattner-conjecture-53"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerConjecture.result"),
                H("The count, the cubic exclusion and zero multiplicity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(
                    "D5/L/LinearAlgebra/blattner2026nilpotenttridiagonal")),
                Blocks(
                    Paragraph(Text("For each natural K at least four, put m = 2^K - 1. Count ordered sign words of length m - 1. The integer matching polynomial starts at 1 on zero and one vertices and adds the last edge weight times X times the two-vertex deletion at each step.")),
                    Paragraph(Text("Exactly 3 times 2^(K - 1) words have degree two, and every word avoids degree three. Edge signs 1 and -1 correspond to matrix entries 1 and i. The matrix has zero diagonal and opposite off-diagonals. Its zero eigenvalue has algebraic multiplicity m minus twice the degree of the matching polynomial. Therefore multiplicity m - 6 is excluded.")),
                    Paragraph(Text("For the count, the zero residue class and the two quadratic residue classes each contribute 2^(K - 1). For the exclusion, modular coefficient certificates handle K = 4, 5 and the remaining quadratic label at K = 6. For K at least seven, the proof excludes all but the ordinary fold with nonzero defects, then rules out that case by trace and root bounds."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("blattner-quadratic-cubic-continuants"), ResolutionKind.Proved))),
        []));
}
