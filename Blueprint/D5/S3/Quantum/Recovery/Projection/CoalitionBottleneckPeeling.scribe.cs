using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class CoalitionBottleneckPeelingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact uniform coalition bottleneck peeling", H("Elimination of a saturated shared-row coalition"), Blocks(
            Describe.Lean(DescribeId.Create("actual-uniform-coalition-peel"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/CoalitionBottleneckPeeling.actual_uniform_coalition_peel"),
                H("All shared row tests and capacities reduce exactly after uniform-block exhaustion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a finite active block U whose per-source capacity is |U|(1-t), a feasible nonnegative shared route at 0<t<=1 exists exactly when the residual row cone on the remaining labels has a feasible route after subtracting |U|(1/t-t) from each residual capacity. The uniform active amplitude test exhausts all active columns internally; explicit finite product-vector perturbations force the total incoming mass from each residual source without assuming an entrywise uniform original route. The converse uses the literal directed cross blocks and the existing actual probability-to-quartic equivalence."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-coalition-0266-attainer"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/CoalitionBottleneckPeeling.actual_coalition_0266_attainer"),
                H("Explicit heterogeneous two-high coalition shared-row attainer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For private counts (0,2,6,6) at risk 7/8, the actual four-source shared route satisfies every probability gate with source capacities (1,3/4,1/4,1/4) in the stated low/high ordering. The explicit rational low matrix and the assembled physical row are checked by the same shared cone. The prior arbitrary-CPTP physical reduction, all heterogeneous residual closed-form families, nonuniform coalition threshold and full operator-level decoder assembly remain written mathematics."))), DescribeRole.Theorem))));
}
