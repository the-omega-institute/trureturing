using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class KummerFibreRealizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/KummerFibreRealization.";
    private const string Digest = "Explicit central Kummer data realize the fibres of scaled paired graph automorphisms.";

    private static DocumentBlock Statement(string declaration, string title, string explanation,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(explanation))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("Central Kummer fibres of paired products"),
        Blocks(
            Paragraph(Text("Let Q be a finite group and let a length code label its right Cayley subdivision. Take arity m ≥ 2 and write n = m − 1 and x(v) for the origin of a vertex v. Fix normalized Kummer data (s,c) over a commutative ring K. The row unit at v is the inverse of s(x(v)). The terminal edge of a chain from x to xt carries c(x,t). The other edges have weight one and all weights outside the support vanish.")),
            Paragraph(Text("The construction realizes the fibres specified by these given data. The comparison with arbitrary fppf central extensions remains pending.")),
            Statement("Data", "Central Kummer data",
                "The unit s(1) is one. The unit-valued cocycle c is normalized and c(q,r)^n = s(qr)/(s(q)s(r)).", DescribeRole.Definition),
            Statement("liftParameters", "Parameters of a Kummer lift",
                "Over a coefficient map φ, a unit z with z^n = φ(s(q)) gives the phase zφ(c(q,x(v))) at v. Its power is the ratio of the row units at v and qv. The cocycle equation supplies compatibility on terminal edges, and ordinary edges preserve the origin.", DescribeRole.Definition),
            Statement("lift_mul", "Composition of lifts",
                "For m ≥ 2, the composite of the q-lift with coordinate z after the r-lift with coordinate y is the qr-lift with coordinate zyφ(c(q,r))."),
            Statement("lift_natural", "Change of coefficient ring",
                "For m ≥ 2, applying a ring map to the output agrees with applying the transported lift to the mapped input coordinates."),
            Statement("classify_fibre", "Kummer coordinates on permutation corners",
                "For m ≥ 2 and an injective Cayley subdivision length code, the action on each nonzero canonical permutation corner has a unique quotient label q and a unique Kummer coordinate z in the corner ring. The projected action equals the lift of that point on both tags. The subdivision recovers q from the permutation. Unit weights propagate the phase comparison along weak paths, and normalization recovers z at the identity core. This classification permits a quotient label whose fibre has no base-field point."),
            Statement("simple_over", "Simplicity over extension fields",
                "For m ≥ 2, the scaled product is simple over any field receiving a coefficient map from K. The constant products form a basis over that field. Isolating one coordinate in a product shows that an absorbing submodule for the scaled product also absorbs the unscaled product. The strong connectivity of the subdivision then implies simplicity."),
            Statement("Points", "Quotient partition and scalar",
                "A point consists of a complete orthogonal idempotent partition e indexed by Q and a scalar z with zⁿ = Σ(q) e(q)φ(s(q)).", DescribeRole.Definition),
            Statement("pointsEquiv", "All automorphisms over a coefficient ring",
                "For m ≥ 2 and an injective Cayley subdivision length code, assembly gives a bijection between partition-and-scalar points and automorphisms. Assembly acts on each corner by the corresponding Kummer lift. Conversely the canonical permutation idempotents and the unique local coordinates reconstruct the partition and scalar.", DescribeRole.Definition),
            Statement("assemble_natural", "Change of coefficient ring on all points",
                "For m ≥ 2, mapping both the idempotents and scalar commutes with assembly on coordinates."),
            Statement("assemble_mul", "Composition on partitions",
                "Convolve the two quotient partitions. Multiply the two scalars by the sum of φ(c(q,r)) weighted by the common refinement idempotents e(q)f(r). For m ≥ 2, the resulting point assembles to the composite automorphism."),
            Statement("affineAut", "Affine representation",
                "Adjoin a root of Zⁿ − s to the algebra of functions Q → K, with s viewed as a function on Q. For m ≥ 2 and an injective Cayley subdivision length code, its K-algebra maps to a coefficient algebra correspond to automorphisms of the scaled product.", DescribeRole.Definition),
            Statement("affineAut_natural", "Naturality of affine representation",
                "For m ≥ 2 and an injective Cayley subdivision length code, postcomposing a point of the coordinate algebra with a coefficient algebra map commutes with the automorphism on each input and output coordinate."),
            Statement("affineAut_mul", "Affine convolution",
                "For m ≥ 2 and an injective Cayley subdivision length code, convolution of algebra maps, given on their partitions and scalars by the refinement formula, corresponds to composition of the associated automorphisms."),
            Paragraph(Text("For K = F₂(u), Q cyclic of order two with nonidentity element t, and arity three, take s(t) = u and c(t,t) = u⁻¹. The integer degree of a nonzero rational function doubles under squaring, so the t-fibre is empty over K. In the square-zero extension of K[v]/(v² − u) by ε, the two distinct coordinates v and v(1 + ε) belong to that fibre. Each squares to the identity under the cocycle law, and their product has scalar 1 + ε.")))));
}
