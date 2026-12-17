using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.FiniteFields;

internal sealed class ProjectiveSidonDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/FiniteFields/ProjectiveSidon.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CharacterSums/nagyweiner2026extremalsecants");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Affine normalization and sound finite certificates for projective 2-Sidon sets.",
        H("Projective 2-Sidon sets over fields"),
        Blocks(
            Describe.Lean(DescribeId.Create("projective-sidon-definition"),
                DeclarationHandle.Create(Prefix + "IsProjectiveTwoSidon"),
                H("Projective 2-Sidon sets"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Let F be a field with decidable equality and s a finite "
                        + "subset of F. The predicate IsProjectiveTwoSidon s holds exactly when, for every "
                        + "a, b, c in F with b² − ac ≠ 0, at most two two-element subsets "
                        + "{u,v} of s satisfy auv + b(u+v) + c = 0.")),
                    Paragraph(Text("The function equation evaluates this symmetric expression, "
                        + "and solutionPairs s a b c collects the two-element subsets of s "
                        + "satisfying it. Each unordered pair has distinct endpoints and is "
                        + "counted once. Scaling the triple by a nonzero scalar multiplies "
                        + "the equation by that scalar and the discriminant by its square, "
                        + "so the condition depends only on the projective class."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("projective-sidon-upper-certificate"),
                DeclarationHandle.Create(Prefix + "card_le_of_certificate"),
                H("Upper bound from a normalized obstruction certificate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let F be a finite field with decidable equality, remaining "
                        + "a list of elements of F whose multiset consists of exactly one copy "
                        + "of each element other than 0 and 1, and n a natural number. "
                        + "Suppose rejects (0 :: 1 :: l) returns true for every length-n "
                        + "sublist l of remaining. Then every finite subset s of F satisfying "
                        + "IsProjectiveTwoSidon s has cardinality at most n + 1.")),
                    Paragraph(Text("The Boolean function rejects searches six-position sublists "
                        + "for a partition into three pairs. The cross product of the rows "
                        + "(uv,u+v,1) of two pairs proposes coefficients. A successful check "
                        + "verifies the nonzero discriminant and three distinct two-element "
                        + "solution pairs with endpoints in the candidate list, certifying "
                        + "a violation of the predicate.")),
                    Paragraph(Text("The property passes to subsets and is preserved by "
                        + "x ↦ r + dx with d ≠ 0. Substitution of this affine map into the "
                        + "equation replaces the coefficients by "
                        + "(ad²,(ar+b)d,ar²+2br+c), whose discriminant is "
                        + "d²(b² − ac). Any set of cardinality at least n + 2 satisfying "
                        + "the predicate has an (n + 2)-element subset that can be mapped "
                        + "to a set containing 0 and 1. Its other n elements occur as a "
                        + "length-n sublist of remaining, so the assumed certificate "
                        + "excludes the normalized set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("projective-sidon-lower-certificate"),
                DeclarationHandle.Create(Prefix + "checkGood_sound"),
                H("Soundness of the candidate check"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let F be a finite field with decidable equality, remaining "
                        + "a list of elements of F whose multiset consists of exactly one copy "
                        + "of each element other than 0 and 1, and s any list of elements of F. "
                        + "If checkGood remaining s returns true, then IsProjectiveTwoSidon "
                        + "holds for s.toFinset, the finite subset of field elements appearing "
                        + "in s.")),
                    Paragraph(Text("The Boolean function checkGood enumerates coefficient triples "
                        + "(0,1,c) and (1,b,c) using the field elements in 0 :: 1 :: remaining. "
                        + "For each triple with nonzero discriminant, it checks a bound of two "
                        + "on the number of distinct endpoint sets of solution pairs of list "
                        + "positions. Every two-element solution subset of s.toFinset occurs "
                        + "in that count. A candidate list with repeated elements can also "
                        + "contribute singleton sets to the count.")),
                    Paragraph(Text("If a = 0, admissibility gives b ≠ 0, and scaling by "
                        + "b⁻¹ gives a triple of the first form. If a ≠ 0, scaling by a⁻¹ "
                        + "gives a triple of the second form. These scalings preserve "
                        + "admissibility and unordered solution pairs, so the check implies "
                        + "the required bound for every admissible triple."))),
                DescribeRole.Theorem))));
}
