using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions.ChernEichhornFuSellers;

internal sealed class CefsExactBijectionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Partitions/ChernEichhornFuSellers/ExactBijection";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/cherneichhornfusellers2026pdobijection");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Weight halving with exact distinct-size count and a reverse map.",
            "external-open-problem-resolution"),
        H("A bijective proof of equation (6.1)"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cefs-exactbijection-paperpart"),
                DeclarationHandle.Create(Module + ".paperPart"), H("The designated copy at each odd size"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("A size is absent or has a pair (a,b) of numbers of copies before and after its designated copy. "
                        + "The paper's multiplicity and one-based position are (a+b+1,a+1). The optional record map "
                        + "recovers the two counts by subtraction."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cefs-exactbijection-exactequiv"),
                DeclarationHandle.Create(Module + ".exactEquiv"), H("The coefficientwise equivalence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural n and k, the source consists of designated odd partitions of weight 2n with "
                        + "exactly k occupied sizes. The target consists of ordered pairs of designated odd partitions of "
                        + "total weight n whose distinct-size counts add to k. Each occupied size contributes separately "
                        + "in each component. The finite support records both the size and the mark at that size.")),
                    Paragraph(Text("Read label words in increasing size order, putting the first component before the second on the "
                        + "pair side. Conjugate the decorated map by these enumerations and cancel the larger count fibres "
                        + "by alternating paths. Forward traversal uses the decorated halving and the inverses of the "
                        + "higher-count matches. Reverse traversal uses the higher-count matches and the inverse decorated "
                        + "halving. For k greater than 2n both sides are empty. The equivalence includes n=k=0, where it "
                        + "maps the empty partition to the pair of empty partitions.")),
                    Paragraph(Text("Taking the cardinality of this equivalence gives the coefficient of q to the power n and x to "
                        + "the power k in equation (6.1), whose generating-function identity Fu and Sellers proved. The source paper "
                        + "gives the unrefined PDO bijection. The resolution here concerns the distinct-size-preserving refinement."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cefs-exactbijection-result"),
                DeclarationHandle.Create(Module + ".result"), H("The bijective refinement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every n and k, the equivalence of the two coefficient fibres exists. "
                    + "Its forward map is halve and its inverse is double."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chern-eichhorn-fu-sellers-2026-pdo-distinct-sizes"),
                    ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("cefs-exactbijection-halve-weight"),
                DeclarationHandle.Create(Module + ".halve_weight"), H("Weight under halving"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Twice the sum of the two output weights equals the original marked partition's weight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cefs-exactbijection-halve-count"),
                DeclarationHandle.Create(Module + ".halve_count"), H("Distinct sizes under halving"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The sum of the two output distinct-size counts equals the original distinct-size count."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cefs-exactbijection-double-weight"),
                DeclarationHandle.Create(Module + ".double_weight"), H("Weight under doubling"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The weight after the inverse equals twice the sum of the two input weights."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cefs-exactbijection-double-count"),
                DeclarationHandle.Create(Module + ".double_count"), H("Distinct sizes under doubling"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The inverse's distinct-size count equals the sum of the two input distinct-size counts."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cefs-exactbijection-double-halve"),
                DeclarationHandle.Create(Module + ".double_halve"), H("The inverse recovers the input partition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Doubling the halved pair recovers the original designated odd partition, with the original mark "
                        + "at every occupied size."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cefs-exactbijection-halve-double"),
                DeclarationHandle.Create(Module + ".halve_double"), H("Halving recovers the input pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Halving the doubled partition recovers both designated odd partitions in their original order, "
                        + "with their original marks."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cefs-exactbijection-output-nonempty-iff"),
                DeclarationHandle.Create(Module + ".output_nonempty_iff"), H("Exactly which coefficients have objects"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The pair fibre is inhabited at (0,0) and at exactly those positive k with k squared at most 2n. "
                        + "The same condition holds for the input fibre by the equivalence. The minimal weight for r "
                        + "occupied odd sizes is r squared. Split k as evenly as possible between the two components and "
                        + "add any surplus to the copies of size one."))),
                DescribeRole.Theorem))));
}
