using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PluckingPolynomial;

internal sealed class IbarraOpenProblem42Document : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/PluckingPolynomial/IbarraOpenProblem42.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ibarra2023plucking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An eight-edge plane rooted tree with anti-unimodal delays refutes Ibarra et al.'s Open Problem 4.2.",
        H("A counterexample to anti-unimodal delay plucking"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ibarra-open-problem-42-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("Open Problem 4.2"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "For every finite plane rooted tree and every assignment of positive integer delays to "
                        + "its leaves, read the delays in left-to-right order. If the delays weakly decrease "
                        + "to a valley and then weakly increase, the claim asks for a coefficient peak from "
                        + "degree zero through the degree of the delayed plucking polynomial. The coefficients "
                        + "must weakly increase up to that peak and weakly decrease thereafter. A valley or peak "
                        + "can occur at an endpoint.")),
                    Paragraph(Text(
                        "The source gives the root-only tree polynomial 1. The displayed sum in "
                        + "Definition 1.7 and the mixed-delay Example 1.8 specify the deletion rule for "
                        + "a nonempty tree. Each leaf of delay one contributes "
                        + "the polynomial after its removal multiplied by q raised to the number of edges "
                        + "to the right of its path to the root. A surviving leaf of delay d gets delay "
                        + "max(1, d − 1), and a newly exposed leaf gets delay one. A nonempty tree with "
                        + "no eligible leaf contributes zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ibarra-open-problem-42-result"),
                DeclarationHandle.Create(Owner + "result"),
                H("The strict coefficient dip"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "At the root r, place the chain r–x–a to the left of r–y–z. At z, place "
                        + "z–u–b to the left of z–v–c. Assign delays 1, 1, 3 to a, b, c from left "
                        + "to right. These delays are anti-unimodal with a valley at the left endpoint.")),
                    Paragraph(Text(
                        "In first-child, next-sibling form, the exponent of each pluck is the sum of "
                        + "the sizes of the right sibling forests along the path. The Lean model constructs "
                        + "the polynomial by summing one monomial for each complete plucking order, with "
                        + "its total exponent. For this witness, the proof computes that the coefficients "
                        + "at degrees 10, 11 and 12 are respectively 8, 7 and 8.")),
                    Paragraph(Text(
                        "The coefficient at degree 12 is nonzero, so all three indices lie in the "
                        + "coefficient range. A peak at degree 11 or later would require 8 ≤ 7 "
                        + "on the increasing side. A peak before degree 11 would require 8 ≤ 7 "
                        + "on the decreasing side."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ibarra-2023-open-problem-4-2"),
                    ResolutionKind.Refuted))), []));
}
