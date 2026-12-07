using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class FoldedTransportGramDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/FoldedTransportGram";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact integer Gram identities for direct and folded quaternion transport.",
        H("Gram determinant of direct and folded transport"),
        Blocks(
            Describe.Lean(DescribeId.Create("direct-folded-transport-gram"),
                DeclarationHandle.Create($"{Module}.direct_folded_transport_gram"),
                H("The three-point Gram determinant gives the cleared rotor loss"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let X,Y,Z be integer quaternions of common squared norm N. "
                        + "Write U=X·Y, V=Y·Z, W=X·Z. Use the homogeneous rotors "
                        + "F=conj((N+conj(X)Y)(N+conj(Y)Z)) and D=conj(N+conj(X)Z). "
                        + "Here N denotes the corresponding scalar quaternion when added to a quaternion.")),
                    Paragraph(Text("For K=(F·F)(D·D), L=F·D, M=2(N+U)(N+V)(N+W), "
                        + "and Δ=N³+2UVW−N(U²+V²+W²), the cleared identity is M(K−L²)=ΔK. "
                        + "The product laws and equal norms give K=4N³M and K−L²=4N³Δ.")),
                    Paragraph(Text("For positive N and nonantipodal endpoint pairs, the two homogeneous "
                        + "rotors represent the direct and folded shortest-arc round Levi-Civita transport "
                        + "in left-trivialized tangent frames. Their projective loss is then Δ/M. "
                        + "The Lean statement is the integer identity, valid even when the geometric normalizers vanish."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("right-join-transport-gram"),
                DeclarationHandle.Create($"{Module}.right_join_transport_gram"),
                H("The right join has an exact closed loss formula"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With the same integer rotors and overlaps, assume NW=UV. "
                        + "Then 2(N²+UV)(K−L²)=(N−U)(N−V)K.")),
                    Paragraph(Text("The right-join condition makes the mixed Gram defect vanish in a "
                        + "polynomial factorization; the previously derived norm and loss factors yield the identity. "
                        + "In the acute nondegenerate round geometry, the logarithmic clock agrees along both "
                        + "routes and the projective loss is (N−U)(N−V)/(2(N²+UV)), which is positive."))),
                DescribeRole.Theorem)),
        []));
}
