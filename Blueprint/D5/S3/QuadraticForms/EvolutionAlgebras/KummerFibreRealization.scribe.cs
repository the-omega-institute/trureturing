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
            Paragraph(Text("Let Q be a finite group and let an injective length code label its right Cayley subdivision. Write x(v) for the origin of a vertex v and n = m − 1 for the exponent in arity m. The row unit at v is the inverse of s(x(v)). The terminal edge of a chain from x to xt carries c(x,t). The other edges have weight one and all weights outside the support vanish.")),
            Statement("Data", "Central Kummer data",
                "The unit s(1) is one. The unit-valued cocycle c is normalized and c(q,r)^n = s(qr)/(s(q)s(r)).", DescribeRole.Definition),
            Statement("liftParameters", "Parameters of a Kummer lift",
                "Over a coefficient map φ, a point z with z^n = φ(s(q)) gives the phase zφ(c(q,x(v))) at v. Its power is the ratio of the row units at v and qv. The cocycle equation supplies compatibility on terminal edges, and ordinary edges preserve the origin."),
            Statement("lift_mul", "Composition of lifts",
                "The composite of the q-lift with coordinate z after the r-lift with coordinate y is the qr-lift with coordinate zyφ(c(q,r))."),
            Statement("lift_natural", "Change of coefficient ring",
                "Applying a ring map to the output agrees with applying the transported lift to the mapped input coordinates."),
            Statement("classify_fibre", "Kummer coordinates on permutation corners",
                "On each nonzero canonical permutation corner, the action has a unique quotient label q and a unique Kummer coordinate z in the corner ring. The projected action equals the lift of that point on both tags. The subdivision recovers q from the permutation. Unit weights propagate the phase comparison along weak paths, and normalization recovers z at the identity core. This classification permits a quotient label whose fibre has no base-field point."))));
}
