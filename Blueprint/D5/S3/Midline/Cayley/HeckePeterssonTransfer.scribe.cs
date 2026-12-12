using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Midline.Cayley;

internal sealed class HeckePeterssonTransferDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Midline/Cayley/HeckePeterssonTransfer.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite inverse-coset average supplies common Petersson adjoints and faithful evaluation of native Hecke families.",
        H("Common Petersson adjoints and faithful evaluation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("native-common-petersson-adjoint"),
                DeclarationHandle.Create(Module + "exists_hecke_petersson_adjoint"),
                H("One companion at every signature"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every admissible native datum D and every p in Data.heckeAlgebra, there is one q in the same algebra such that, for every signature s, every space V of that signature and every pair x,y in D.principalForms V, the original Petersson products satisfy inner(p x,y)=inner(x,q y). " +
                    "The witness is simultaneous across all spaces, rather than a separate finite-dimensional adjoint chosen at each endpoint.")),
                    Paragraph(Text(
                    "Write one finite off-chosen representative as a=sum c_g[g] and put K=D.chosenLevel. For each g use H_g=K intersect g inverse K g, d_g=[K:H_g], and b_g=(1/d_g) sum over qH_g in K/H_g of [q g inverse q inverse]. The companion representative is sum conjugate(c_g)b_g. " +
                    "Compactness and openness give finite positive d_g. Right H_g invariance and permutation of left cosets show that the averaged operator preserves K-fixed forms. Every conjugated inverse stays trivial at the chosen places. Petersson unitarity supplies the adjoint identity and cancels d_g. " +
                    "The construction is an adjoint for operator families; the raw group-algebra representative can depend on the coset choices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-faithful-hecke-evaluation"),
                DeclarationHandle.Create(Module + "heckeOnGood_eq_zero_iff"),
                H("Trace comparison detects the same zero operators"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every admissible D, spaces V,Vprime of signatures s,sprime, both native HasGap families and both HasRigidLabels witnesses, every common p acts as zero on goodForms V if and only if it acts as zero on goodForms Vprime. Both products are the original Petersson products. Zero-dimensional good spaces are included.")),
                    Paragraph(Text(
                    "Restrict the common companion q to the good forms using the existing commutation with the principal representation. Apply trace_heckeOnGood_eq to q times p. In orthonormal coordinates its trace is the trace of the conjugate transpose of the matrix of p times that matrix, which vanishes exactly when p vanishes. " +
                    "The construction of the common finite companion is essential; equal unstarred traces alone do not supply this positive-square test.")),
                    Paragraph(Text(
                    "For the auxiliary theta application, kappa remains A_j times the complete AuxPair.gramFactor, including the level index, both twist cardinalities, residue powers and denominator. The two actual complete Rallis HasSum endpoint identities must still identify their respective operators. " +
                    "The kernel criterion gives neither those endpoint identities nor a prescribed marked-vector identification, an infinite compatible tower or a completed-zeta realization. No Riemann-hypothesis premise is used."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Zeros/GRH/New/Trace/GoodFormTransfer"))]));
}
