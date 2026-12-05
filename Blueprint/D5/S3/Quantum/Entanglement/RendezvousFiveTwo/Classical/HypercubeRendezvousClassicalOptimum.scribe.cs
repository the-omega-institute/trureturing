using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical;

internal sealed class HypercubeRendezvousClassicalOptimumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact bridge from parity-class win bounds to all classical shared-random strategy values.",
        H("Exact bridge from parity-class win bounds to all classical shared-random strategy values."),
        Blocks(
            Node("strategy", "Strategy", "An arbitrary complete table from five-bit vertices to two-coordinate moves.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("wincount", "winCount", "Count ordered promised inputs where the two deterministic tables satisfy the published disjoint-union winning predicate.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("witness-attains", "witness_attains", "There is a pair of complete legal deterministic response tables with exactly 72 wins on the 160 ordered promised inputs.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("deterministic-upper-of-fiberbound", "deterministic_upper_of_fiberBound", "A universal bound of 36 wins per parity class implies at most 72 wins for every pair of full deterministic response tables.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("deterministicbox", "deterministicBox", "The correlation is one at the prescribed pair of table entries and zero otherwise.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("strategypair", "StrategyPair", "A pair of local complete response tables.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("isclassical", "IsClassical", "The correlation is a mixture over all pairs of deterministic tables, with nonnegative real weights summing to one. Any input-independent shared or local randomness induces these weights by sampling the full tables before the inputs.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("classicalvalues", "classicalValues", "The real values of correlations satisfying IsClassical, evaluated by the same uniform value function as the quantum game.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("maximum-of-fiberbound", "maximum_of_fiberBound", "Given the universal 36-win bound in one parity class, the greatest element of classicalValues is 9/20.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
