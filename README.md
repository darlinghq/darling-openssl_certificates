# darling-openssl_certificates

The root certificates that programs in [Darling](https://github.com/darlinghq/darling) trust. They come from Apple's open source [security_certificates](https://github.com/apple-oss-distributions/security_certificates) project.

| Path | Contents |
|---|---|
| `certs` | The trusted roots, as PEM files |
| `security-bundle-resources` | Other data for the Security framework, such as blocked certificates |
| `scripts` | Scripts that import the certificates and generate the bundle |
| `tests` | Tests |

The build installs them in two forms: `/System/Library/OpenSSL/certs` has the PEM files, named after the hash of their subject, and `/System/Library/Security/Certificates.bundle` is for the Security framework.

## Building

This repository is built as part of Darling, where it's the `src/external/openssl_certificates` submodule. It needs the `openssl` command and Python 3. See the [build instructions](https://docs.darlinghq.org/build-instructions.html).

## Updating the certificates

Check out security_certificates at a release tag and import it:

```sh
scripts/import-security-certificates.py <path to security_certificates>
```

This needs the Python `cryptography` module. The comment at the top of the script says which roots it leaves out, and why.

## Testing

```sh
python3 -m unittest discover -s tests
```

`tests/test_bundle_contents.py` checks the certificates against the release they were imported from, so update it when you import a new one.

## Contributing

See [Contributing](https://docs.darlinghq.org/contributing/index.html) for how to submit a pull request.
