using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra;

internal sealed class QuadraticCayleyTorusDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Algebra/QuadraticCayleyTorus.";

    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Algebra/conrad2026linearcharacters");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Cayley map of a quadratic algebra identifies units modulo scalars with norm-one elements at nonzero discriminant. Its kernel and its range are determined in every case.",
        H("The Cayley isomorphism of a quadratic algebra"),
        Blocks(
            Paragraph(Text("Let K be any field and Q the quadratic algebra with basis 1, ω and ω² = a + bω. Write star for its conjugation, N for its norm and b² + 4a for its discriminant. Units of Q modulo nonzero scalars form the open part of the projective line over K where N does not vanish.")),
            Paragraph(Text("For K the rational numbers, a = -1 and b = 0, the norm q² + p² of q + pω vanishes only at zero. The quotient is then the whole rational projective line and the norm-one elements are the rational points of the unit circle. The last theorem of this page therefore contains the rational Cayley parametrization together with its group law, its inverse and the antipode.")),
            Paragraph(Text("For a separable quadratic field extension surjectivity is the quadratic case of Hilbert's Theorem 90. The page adds the split algebra and the exact behaviour at discriminant zero.")),
            Node("norm-one-map", "The normalized Cayley map", "cayley", DescribeRole.Definition,
                "A unit z is sent to z times the conjugate of its inverse, which is z divided by star z. The value lies in the unitary submonoid, whose elements are precisely those of norm one, and the map is a monoid homomorphism."),
            Node("scalar-units", "Scalar units", "scalars", DescribeRole.Definition,
                "This is the image of the nonzero elements of K inside the unit group of Q."),
            Node("scalar-kernel-criterion", "When the kernel consists of scalars", "cayley_ker_eq_scalars_iff", DescribeRole.Theorem,
                "For all a and b in K, the kernel of the Cayley map equals the scalar units if and only if it is not the case that both 2 = 0 in K and b = 0.",
                "A unit lies in the kernel when it is fixed by conjugation. If y is its ω-coordinate, this says 2y = 0 and by = 0, so y vanishes unless 2 and b are both zero. In the exceptional case conjugation is the identity, so the kernel is the whole unit group. It contains a unit x + ω, because x² - a cannot vanish at both x = 0 and x = 1."),
            Node("surjectivity-criterion", "When every norm-one element is attained", "cayley_surjective_iff", DescribeRole.Theorem,
                "For all a and b in K, the Cayley map is surjective onto the norm-one elements if and only if b² + 4a is nonzero, or 2 = 0 in K and a is not a square in K. The characteristic is arbitrary and the algebra may split as K × K.",
                "Suppose the discriminant is nonzero and w has norm one with w ≠ -1. If 1 + w had norm zero, the trace of w would be -2, and the identity relating trace, norm and discriminant would force the ω-coordinate of w to vanish and then w = -1. Hence 1 + w is a unit, and its Cayley image is w. The element -1 is the image of ω - star ω, whose square is the discriminant.",
                "Suppose the discriminant is zero. Outside characteristic two, a unit mapping to -1 would have norm zero, so -1 is missed. In characteristic two the condition gives b = 0. If a = c², the element 1 + c + ω has norm one and differs from 1, while the Cayley map is constantly 1. If a is not a square, the only element of norm one is 1, and the map is surjective.",
                "The two criteria together show that the kernel is scalar and the map is surjective exactly at nonzero discriminant. An imperfect field of characteristic two with b = 0 and a not a square has a surjective Cayley map at discriminant zero."),
            Node("cayley-isomorphism", "The isomorphism and its inverse", "cayley_quotient_equiv", DescribeRole.Theorem,
                "Assume b² + 4a is nonzero. There is a group isomorphism from units modulo scalars onto norm-one elements with the following readings. The class of z goes to the Cayley image of z, which equals z² divided by N(z). For every norm-one w ≠ -1 the element 1 + w is a unit and its class is the preimage of w. The element ω - star ω is a unit and its class is the preimage of -1.",
                "In rational circle coordinates write z = q + pω with ω² = -1. The formula z² / N(z) has coordinates (q² - p²)/(q² + p²) and 2pq/(q² + p²). The preimage of (x, y) other than (-1, 0) is the class of the pair with q = 1 + x and p = y, while (-1, 0) comes from the pair with q = 0.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, params string[] prose) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            role == DescribeRole.Theorem
                ? AssessedProvenance.FromLiterature(Source)
                : AssessedProvenance.FromRepo(),
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]),
            role);
}
