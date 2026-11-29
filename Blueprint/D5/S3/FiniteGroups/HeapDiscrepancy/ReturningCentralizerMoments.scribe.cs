using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class ReturningCentralizerMomentsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/ReturningCentralizerMoments";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "What information is carried by counts with successively more commuting partners?",
        H("Recovering centralizer sizes from commuting partners"),
        Blocks(
            Paragraph(Text("Fix a finite group and a power n. Choose a point whose nth power is the identity. " +
                "Each of s labeled partners must commute with this point. The partners are chosen independently " +
                "and may repeat. If the point has c possible partners, it contributes c to the first count " +
                "and c squared to the second. At s = 0 each returning point contributes once.")),
            Describe.Lean(DescribeId.Create("returning-star-sum"),
                DeclarationHandle.Create(Module + ".starCount_eq_sum"),
                H("Counting by centralizer size"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Group the returning points by their centralizer size. For a list of " +
                    "k distinct candidate sizes covering every returning point, the total is the sum of " +
                    "each bin count times its size to the power s. Extra candidate sizes have empty bins.")))),
            Describe.Lean(DescribeId.Create("returning-star-window-bins"),
                DeclarationHandle.Create(Module + ".histogram_eq_of_star_window"),
                H("Recovering the bins from k consecutive counts"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use one list of k distinct candidate sizes covering both finite groups. " +
                    "Suppose their counts agree for s = t through t + k − 1, for a natural number t. " +
                    "Weight each bin difference by its size to the power t. The k equations are a " +
                    "Vandermonde system over the integers. Distinct sizes force the weighted differences " +
                    "to vanish. At a positive size we can cancel its power. A candidate size of zero " +
                    "also has equal bins because every group element commutes with the identity.")))),
            Describe.Lean(DescribeId.Create("returning-star-window-counts"),
                DeclarationHandle.Create(Module + ".starCount_eq_of_window"),
                H("Predicting every partner count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Insert the recovered bin equalities in the grouping formula. " +
                    "The counts now agree for every natural number of partners, including those " +
                    "before the observed window. For the cyclic group of order two at n = 1, only " +
                    "the identity returns. Its bin has size two and multiplicity one, giving " +
                    "1, 2, 4, 8 for zero through three partners.")))),
            Paragraph(Text("The window length uses a common covering list. Reconstructing a group up " +
                "to isomorphism from its bin counts requires additional information about the family."))),
        []));
}
