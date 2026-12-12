using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid;

internal sealed class ProjectiveIncidenceOverF47Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47";
    private static readonly LibraryNoteRef LowerBound =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/gopiguruswamiyekhanin2018mrlrc");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Three families of 105 directions in the projective plane over the field of order 47 admit a common transversal line.",
            "evidence-not-specified-by-formal-manifest"),
        H("Three families of directions over the field of order 47"),
        Blocks(
            Paragraph(Text("Work in a three-dimensional vector space over the field of order 47. A nonzero vector represents its one-dimensional subspace. A nonzero linear functional represents the projective line of directions in its kernel. Every line has the same number of representing functionals, so counting functionals gives the uniform proportion of lines.")),
            DescribeTheorem("first_moment", "First incidence moment",
                "For 105 nonzero indexed vectors, sum over the 103822 nonzero functionals the number of vectors they annihilate. Each vector has 2208 nonzero annihilators, giving the sum 231840."),
            DescribeTheorem("second_moment", "Second incidence moment",
                "If every two differently indexed vectors are linearly independent, the sum of the squares of the same counts is 734160. The diagonal terms contribute 231840. Each of the 105 times 104 ordered off-diagonal pairs contributes 46."),
            DescribeTheorem("meeting_bound", "Proportion of lines meeting a family",
                "Cauchy–Schwarz bounds the number of nonzero functionals annihilating at least one of the 105 vectors. The total count squared is at most this number times the second moment. The resulting fraction is at least 30240/42883, which exceeds two thirds."),
            DescribeTheorem("incidence", "A dependent transversal triple",
                "In the three-dimensional space over the field of order 47, take three indexed families of 105 vectors each. " +
                "Within each family, assume that vectors at distinct indices are linearly independent. " +
                "Each index has a distinct partner, so every vector is nonzero. " +
                "The proportions of lines meeting the three families sum to more than two. Some line meets all three. " +
                "One vector from each family then lies in the kernel of the same nonzero functional, giving a dependent triple. " +
                "This is the finite incidence argument used in the local reconstruction code lower bound."))));

    private static DocumentBlock DescribeTheorem(string name, string title, string text) =>
        Describe.Lean(DescribeId.Create("projective-incidence-f47-" + name.Replace("_", "-")),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LowerBound), Blocks(Paragraph(Text(text))), DescribeRole.Theorem);
}
