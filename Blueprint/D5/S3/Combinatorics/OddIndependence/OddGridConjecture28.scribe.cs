using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.OddIndependence;

internal sealed class OddGridConjecture28Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/OddIndependence/OddGridConjecture28.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/caro2025oddindependencegrids");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The odd-independence density of integer grids tends to one half.",
        H("Caro, Petruševski, Škrekovski and Tuza’s Conjecture 28"),
        Blocks(
            Describe.Lean(DescribeId.Create("density"), DeclarationHandle.Create(Prefix + "oddGridDensity"),
                H("Odd-independence density in the full integer grid"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "For dimension d the vertices are the integer d-tuples. An edge changes one " +
                        "coordinate by +1 or −1. A set S is admissible if it is independent and each " +
                        "vertex outside S has finitely many neighbors in S, with count zero or odd.")),
                    Paragraph(Text(
                        "For each side length n and each lower corner a in the integer lattice, count S " +
                        "in the box of points x satisfying aᵢ ≤ xᵢ < aᵢ + n in all d coordinates and divide " +
                        "by nᵈ. Take the supremum over every a at each n and then the limsup as n tends to " +
                        "infinity. The grid density ρ(d) is the supremum of these upper densities over all " +
                        "admissible S."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The published limit assertion"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "As d tends to infinity through positive integers, the odd-independence density " +
                    "ρ(d) of the d-dimensional infinite grid tends to 1/3."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("bounds"), DeclarationHandle.Create(Prefix + "density_bounds"),
                H("Quantitative lower and upper bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every positive integer d, let q be the largest power of two not exceeding " +
                        "2d. Then 1/2 − 1/(2q) ≤ ρ(d) ≤ (2d − 1)/(4d − 1).")),
                    Paragraph(Text(
                        "Reduce each integer coordinate modulo four and apply the cyclic Gray order " +
                        "00, 01, 11, 10. The two moves in each coordinate toggle the two distinct bits " +
                        "of that block. Hence the map gives a bijection on each open neighborhood. " +
                        "Pull back the syndrome set of the binary 2d-cube. Each translated side-four box " +
                        "contains one preimage of every cube word. Boxes of side 4m tile into mᵈ such " +
                        "boxes. For every corner, sandwich a side-n box between boxes of sides " +
                        "4⌊n/4⌋ and 4(⌊n/4⌋ + 1). Both ratios to n tend to one, so the fractions converge " +
                        "uniformly in the corner to the cube fraction.")),
                    Paragraph(Text(
                        "Count edges from the k selected vertices of a translated side-n box into the " +
                        "box enlarged by one step on every face. All 2dk incidences end at unselected " +
                        "vertices. Each recipient has at most 2d − 1 selected neighbors, and there are " +
                        "at most (n + 2)ᵈ − k recipients. After dividing by nᵈ, the boundary factor " +
                        "(1 + 2/n)ᵈ tends to one for each fixed d. The bound holds uniformly in the corner."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("limit"), DeclarationHandle.Create(Prefix + "corrected_limit"),
                H("The limit is one half"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "As d tends to infinity through positive integers, ρ(d) tends to 1/2. The largest " +
                    "eligible power of two q exceeds d. Independently, adjacent pairing in one coordinate " +
                    "bounds the size of an independent set in every even-sided box by half its volume. " +
                    "Enlarging odd sides by one gives the same upper-density bound. The resulting " +
                    "lower bound 1/2 − 1/(2d) and upper bound 1/2 squeeze the sequence."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("Conjecture 28 is false"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The odd-independence density of the d-dimensional integer grid does not tend to " +
                    "1/3 through the positive dimensions. A real sequence has at most one limit, " +
                    "and 1/2 differs from 1/3."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("caro-petrusevski-skrekovski-tuza-grid-conjecture-28"),
                    ResolutionKind.Refuted)))));
}
