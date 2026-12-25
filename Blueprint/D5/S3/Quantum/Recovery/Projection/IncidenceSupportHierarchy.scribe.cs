using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class IncidenceSupportHierarchyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact support hierarchy in constant-multiplicity biregular recovery cones",
        H("Exact support hierarchy in constant-multiplicity biregular recovery cones"), Blocks(
            Describe.Lean(DescribeId.Create("supported-routes-lower"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.supported_routes_lower"),
                H("Every feasible truncated row cone satisfies the incidence-average lower bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Uniform nonempty support subsets give actual rowProbability tests. Exact binomial counting and the finite per-source route budget yield the lower threshold on an arbitrary biregular incidence carrier."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("supported-routes-attain"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.supported_routes_attain"),
                H("A literal own route attains the entire truncated support threshold"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The own route spreads equally over the incident rows. Cauchy bounds the squared overlap by the support cardinal times the inner product, including tests whose two supports differ."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("biregular-support-threshold"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.biregular_support_threshold"),
                H("Exact feasible threshold with integer multiplicity and reference rank"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Combining the two live proofs gives an exact iff for the support-truncated scalar route program with physical same-label denominator n min(n,k) and cross denominator n k. The CPTP and monomial-group attachments remain written mathematics; full support is required for the true unrestricted recovery loss."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("complement-identity-twin-free-hierarchy"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceSupportHierarchy.complement_identity_twin_free_hierarchy"),
                H("The literal complement of identity has no twin columns and realizes the hierarchy"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every column excludes precisely one row, and all columns are distinct. The general hierarchy specializes to arbitrary row degree, demonstrating why a fixed bounded support test family cannot suffice even after exact twin compression."))), DescribeRole.Theorem))));
}
