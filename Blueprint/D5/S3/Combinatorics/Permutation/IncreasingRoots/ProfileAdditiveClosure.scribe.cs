using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.IncreasingRoots;

internal sealed class ProfileAdditiveClosureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/IncreasingRoots/ProfileAdditiveClosure.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two feasible root counts force every proper divisor count in their nonnegative additive span.",
        H("Additive Closure of Increasing-Root Profiles"),
        Blocks(
            Describe.Lean(DescribeId.Create("in-pair"),
                DeclarationHandle.Create(Prefix + "InPair"), H("Nonnegative additive span"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A natural number c is in the span of a and b if there are natural "
                    + "coefficients u and v with u times a plus v times b equal to c."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("root-profile-of-pair"),
                DeclarationHandle.Create(Prefix + "root_profile_of_pair"), H("Additively forced roots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a permutation of n ranks, suppose its proper-root profile contains "
                        + "a and b. A count c with 1 < c < n and c dividing n is in the same profile if "
                        + "it lies in the nonnegative additive span of a and b.")),
                    Paragraph(Text("Use the increasing subsets of the positions as the hereditary family "
                        + "and the two root partitions as the source partitions. The finite Hall construction "
                        + "gives c disjoint increasing parts of size n/c, which are a c-root."))),
                DescribeRole.Theorem))));
}
