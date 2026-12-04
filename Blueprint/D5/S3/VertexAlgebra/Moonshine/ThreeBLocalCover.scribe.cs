using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Moonshine;

internal sealed class ThreeBLocalCoverDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/VertexAlgebra/Moonshine/ThreeBLocalCover";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The local 3B coordinate cover",
        H("The local 3B coordinate cover"),
        Blocks(
            Paragraph(Text("Let K be a characteristic-two field with its algebra over F₂. " +
                "Use the deleted five-coordinate vector space V and swap its first two entries by t. " +
                "The quotient is the actual semidirect product V ⋊ F₂. Put ℓ(v)=v₀+v₁, " +
                "η(v)=v₀v₁, cq(v,w)=Σᵢ<ⱼ vᵢwⱼ and " +
                "cf(v,w)=Tr(K/F₂)(ωΣᵢ vᵢwᵢ²). The parameter ω is arbitrary for the group " +
                "construction and power theorem; the four-element specialization uses a root " +
                "of X²+X+1 in Mathlib's GaloisField 2 2.")),
            Describe.Lean(
                DescribeId.Create("moonshine-three-b-central-cocycle"),
                DeclarationHandle.Create(Module + ".center_cocycle_identity"),
                H("The explicit cocycle"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For labels d=(v,e), h=(w,r), the central cocycle is " +
                    "(cq(v,tᵉw)+eη(w), cf(v,tᵉw)+er). Its identity follows from bilinearity, " +
                    "the η coboundary of cq under t, invariance of cf, and the binary carry identity. " +
                    "The proof expands coordinate polynomials and the eight parity triples, " +
                    "without enumerating vectors or group elements."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-three-b-multiplication"),
                DeclarationHandle.Create(Module + ".coordinate_mul"),
                H("The group law"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In coordinates (v,z,k,e), multiply by (w,z′,k′,r) to obtain " +
                    "(v+tᵉw, z+z′+eη(w)+cq(v,tᵉw), k+k′+cf(v,tᵉw)+er, e+r). " +
                    "The Group instance is proved from the explicit cocycle, including inverses."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-three-b-surjection"),
                DeclarationHandle.Create(Module + ".vectorParity_surjective"),
                H("The vector-parity quotient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every quotient label has the zero-center lift (v,0,0,e). " +
                    "The projection is a group homomorphism for the constructed multiplication."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-three-b-central-kernel"),
                DeclarationHandle.Create(Module + ".vectorParity_kernel"),
                H("Surjection and kernel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The projection to V ⋊ F₂ is surjective by the zero-center section. " +
                    "Its kernel consists exactly of (0,z,k,0); all these elements are central " +
                    "and square to the identity."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-three-b-transposition-square"),
                DeclarationHandle.Create(Module + ".lift_transposition_square"),
                H("The canonical transposition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The canonical pure transposition (0,0,0,1) squares to " +
                    "τ=(0,0,1,0), which is nonidentity and has square one. The er term in the " +
                    "actual multiplication is essential to this identity."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-three-b-universal-fourth-power"),
                DeclarationHandle.Create(Module + ".local_fourth_power"),
                H("Universal fourth powers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every element (v,z,k,e) has fourth power " +
                    "(0, eℓ(v)², 0, 0), independently of its two central coordinates. " +
                    "For e=0 its square is already central. For e=1 the square has vector " +
                    "ℓ(v)(1,1,0,0,0), whose cq diagonal is ℓ(v)² and whose trace diagonal is zero. " +
                    "This gives the group foundations for comparing all lifts of the two fifth-orbit " +
                    "witnesses; the correlated subgroup and class evaluations are further tasks."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moonshine-three-b-binary-trace"),
                DeclarationHandle.Create(Module + ".binary_path_formula"),
                H("The exact F₄ trace orientation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In the actual field GaloisField 2 2, the chosen ω satisfies " +
                    "ω²+ω+1=0, with existence proved from the field's cardinality. Writing " +
                    "x=A+ωB and y=C+ωD for binary A,B,C,D, the scalar trace is " +
                    "Tr(ωxy²)=AC+BD+BC. Summing this identity gives the literal binary cocycle " +
                    "used in the coordinate replay; its orientation is BC, rather than AD."))),
                DescribeRole.Theorem),
            Paragraph(Text("The construction formalizes the coordinate presentation, not its embedding " +
                "in the Monster. The source-bound realization argument uses the 3B centralizer, " +
                "the transposition fibre and normalization of its central correction. Those bridges, " +
                "Moonshine class descent and anomaly coefficients are not conclusions of this module. " +
                "The four-slot escape registration remains unfinished.")))));
}
