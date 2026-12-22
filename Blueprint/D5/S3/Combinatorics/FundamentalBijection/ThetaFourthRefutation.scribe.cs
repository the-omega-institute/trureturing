using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FundamentalBijection;

internal sealed class ThetaFourthRefutationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The proposed fourth-iterate generating function for 231 fails in degree six.",
        H("A Counterexample to the Fourth-Iterate Generating Function"),
        Blocks(Describe.Lean(
            DescribeId.Create("fundamental-bijection-thetafourthrefutation-result"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/FundamentalBijection/ThetaFourthRefutation.result"),
            H("Refutation of the fourth-iterate formula"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Combinatorics/archer2024fundamental")),
            Blocks(Paragraph(Text(
                "The degree-six coefficient for 231 counts 25 permutations of size six that avoid 231 "
                + "and are fixed by the fourth iterate of the fundamental bijection. "
                + "Comparing coefficients through degree six in the proposed power series identity requires 26. "
                + "This refutes the formula asserted jointly for 231 and 312 in Conjecture 5.6 for k = 4."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("archer-laudone-conjecture-5-6-k4"), ResolutionKind.Refuted))),
        []));
}
