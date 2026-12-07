using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Combinatorics;

internal sealed class GrinbergLiberStrictLinkingRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Combinatorics/GrinbergLiberStrictLinkingRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/grinbergliber2026phylogenetic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The four-leaf example of Grinberg and Liber refutes strict linking representation.",
        H("A four-leaf obstruction to strict linking representation"),
        Blocks(
            Describe.Lean(DescribeId.Create("grinberg-liber-four-leaf-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Strict representation of Example 1.2"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take the root r with children u and v, the leaves a and b below u, and the leaves c and d below v. On each edge out of r the integer-valued contribution is the smaller of the descendant count and one. On each leaf edge the contribution is zero. Summing the six contributions counts how many of the two groups the selected set meets. A set is feasible when its sum is maximal among sets of the same size.")),
                    Paragraph(Text(
                        "The claim asks for a directed graph on exactly these four leaves and a list of distinct terminals. For every selected subset, feasibility must be equivalent to its size fitting in the terminal list and a family of vertex-disjoint simple directed paths matching that subset bijectively to the corresponding terminal prefix. A singleton path uses its vertex and has zero edges."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("grinberg-liber-four-leaf-refutation"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The four-leaf example has no strict linking representation"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The full set maximizes, so the list contains all four vertices. The first two terminals link to themselves by singleton paths. They therefore lie in different groups. Write z for the fourth terminal, x for the first or second terminal in its group, y for the other one, and t for the third terminal.")),
                    Paragraph(Text(
                        "Every triple maximizes. Link the triple consisting of x, t and z to the first three terminals. The path ending at y avoids x and t because the other paths end there. Its start is z, and the only vertices available to it are z and y. The path forces the arc from z to y. This arc and the singleton at x link the same-group pair consisting of x and z to the first two terminals. Such a pair fails to maximize."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("grinberg-liber-2026-strict-linking-greedoid"), ResolutionKind.Refuted)),
            Paragraph(Text(
                "The obstruction answers Question 6.1 under the full-vertex definition it cites. For the separate representation that allows auxiliary vertices, the positive flag realization and Boretsky’s network construction give a path model after reversing the arrows. The citation note gives the hypotheses and source locations for that observation.")))));
}
