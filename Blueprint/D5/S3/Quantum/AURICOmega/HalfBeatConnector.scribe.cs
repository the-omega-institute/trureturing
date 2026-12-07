using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class HalfBeatConnectorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/HalfBeatConnector";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact rational projective half-beat connectors and the global meridian reflection.",
        H("Half-beat projective closure and radial reflection"),
        Blocks(
            Describe.Lean(DescribeId.Create("half-beat-connector-closure"),
                DeclarationHandle.Create($"{Module}.two_half_beat_closure"),
                H("The two connector routes have identical homogeneous endpoint"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The products (1+i)(1+j) and (1+j)(1+k) both equal the integer quaternion (1,1,1,1)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("half-beat-gram-data"),
                DeclarationHandle.Create($"{Module}.half_beat_gram_data"),
                H("Exact Gram data of the half-beat diamond"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two intermediate numerators have squared norm two and the endpoint has squared norm four. "
                    + "The raw dot data give four normalized squared overlaps one half, and normalized direct endpoint squared overlap one quarter."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("half-beat-reflect-anchors"),
                DeclarationHandle.Create($"{Module}.reflect_anchors"),
                H("The homogeneous reflection swaps the two endpoint rays"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("It sends one to the endpoint, sends the endpoint to four times one, and sends the two half-beat numerators to twice themselves."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("half-beat-reflect-twice"),
                DeclarationHandle.Create($"{Module}.reflect_twice"),
                H("The square of the reflection is four times the identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every integer quaternion the exact homogeneous reflection applied twice is scalar multiplication by four."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("half-beat-reflect-dot"),
                DeclarationHandle.Create($"{Module}.reflect_dot"),
                H("Reflection scales every integer dot product by four"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The joint dot product of two reflected quaternions is four times their original dot product. "
                    + "The projective normalized comparison is consequently preserved on nonzero inputs."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("meridian-reflect-twice"),
                DeclarationHandle.Create($"{Module}.meridian_reflect_twice"),
                H("The homogeneous meridian involution"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write q=(a,b) with imaginary vector b, B=b·b. The map F(q)=(B,ab) "
                    + "satisfies F(F(q))=aBq on all integer inputs. When a and B are nonzero it induces an involution on rays."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("meridian-reflect-dot"),
                DeclarationHandle.Create($"{Module}.meridian_reflect_dot"),
                H("The direction-dependent squared-norm multiplier"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact squared dot of F(q) with itself is B times the squared dot of q with itself. "
                    + "The normalized meridian reflection consequently multiplies the rational projective norm-square class by the direction's squared norm."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("radial-invariant-eq-iff"),
                DeclarationHandle.Create($"{Module}.radial_invariant_eq_iff"),
                H("The complete radial equality criterion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For integer a,b,c,d, equality ab(c+d)²=cd(a+b)² holds exactly when ad=bc or bd=ac. "
                    + "The polynomial cross difference is (ad−bc)(bd−ac). With positive squared scalar and radial magnitudes, "
                    + "these are equality or reciprocity of the squared radial ratios."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("meridian-reflect-gram-change"),
                DeclarationHandle.Create($"{Module}.meridian_reflect_gram_change"),
                H("Exact cross-meridian squared Gram change"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write p=(a,b), q=(c,d), B=b·b, D=d·d and z=b·d. "
                    + "The reflected squared dot minus BD times the original squared dot equals "
                    + "(BD−a²c²)(BD−z²), with all quantities computed as integers. "
                    + "Positive B,D and nonzero states allow the normalized rational comparison."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("meridian-reflect-heap"),
                DeclarationHandle.Create($"{Module}.meridian_reflect_heap"),
                H("The actual reflection is a state-dependent Omega heap operation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every integer input q=(a,b), take the pure imaginary part b. "
                    + "The existing integer ternary heap [b,q,1] has representative (b times conjugate(q)) times one, "
                    + "which equals the nonlinear map F(q)=(b·b,ab). Ordinary projective rays admit this interpretation when the two components are nonzero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("meridian-reflect-gram-equality"),
                DeclarationHandle.Create($"{Module}.meridian_reflect_gram_eq_iff"),
                H("When the meridian reflection preserves squared overlap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write H=(b·b)(d·d), A=ac, Z=b·d, L=F(p)·F(q) and K=p·q. "
                    + "Then L²=HK² if and only if H=A² or H=Z², by the polynomial factorization and integer zero-product law. "
                    + "The nonzero direction factors allow the projective overlap comparison."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("meridian-reflect-ray-involution"),
                DeclarationHandle.Create($"{Module}.meridian_reflect_ray_twice"),
                H("An involution in the existing Omega projective ray relation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When the scalar and squared imaginary magnitude are nonzero the twice-applied realization differs from q by the nonzero integer scalar aB. "
                    + "The pinned RayEquiv relation therefore proves equality of the two rational rays."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("meridian-reflect-kappa-equality"),
                DeclarationHandle.Create($"{Module}.meridian_reflect_kappa_iff"),
                H("Exact equality of normalized projective fidelities"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonzero p,q with nonzero imaginary squared magnitudes, the normalized kappa of the reflected pair is rationally equivalent to that of the original pair "
                    + "if and only if (b·b)(d·d)=(ac)² or (b·b)(d·d)=(b·d)². The proof uses the existing kappa and IntRatio.value_cross_iff, "
                    + "the norm multiplier and cancellation of the nonzero norm denominator."))),
                DescribeRole.Theorem)),
        []));
}
